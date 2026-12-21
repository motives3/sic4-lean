import Sic4.FlipFour
import Sic4.QuartetFrame
import Sic4.MixedObstruction
import Sic4.ShapeFiniteness

/-! A four-label support from the polarized eigenvalue equation detects
every vector in the original four-space. In particular two distinct
columns cannot become proportional on these four rows. -/

namespace Sic4.SIC
open Matrix Finset
open scoped Matrix

variable (S : SIC)

/-- Orthogonality to the four specified real anchors forces orthogonality
to every vector, by reconstruction in the positive Gram gauge. -/
theorem real_quartet_detects (p : Fin 4 → Label) (inj : Function.Injective p)
    (real : ∀ i j, (S.triple (p 0) (p i) (p j)).im = 0)
    (d : Vec) (orth : ∀ i, overlap (S.v (p i)) d = 0) (v : Vec) : overlap v d = 0 := by
  obtain ⟨T, eq, squares⟩ := (S.real_triples_iff p inj).mp real
  let R := T.dephaseAt (p 0)
  let Q : Quartet R := ⟨p, inj, T.real_sign_prescribed p inj squares no_mixed⟩
  obtain ⟨U, hu, action⟩ := eq.trans (T.dephase_equivalent (p 0))
  have iso (z w : Vec) : overlap (U *ᵥ z) (U *ᵥ w) = overlap z w := by
    rw [overlap, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, hu, one_mulVec, overlap]
  have vanished : Q.M *ᵥ (U *ᵥ d) = 0 := by
    funext i
    obtain ⟨c, hc, act⟩ := action (p i)
    change U *ᵥ S.v (p i) = c • R.v (p i) at act
    have nz : c ≠ 0 := by
      intro z
      rw [z, map_zero] at hc
      exact zero_ne_one hc
    have sc : star (c • R.v (p i)) = star c • star (R.v (p i)) := by funext j; simp
    have e := iso (S.v (p i)) d
    rw [orth i, act, overlap, sc, smul_dotProduct, smul_eq_mul] at e
    have hit : overlap (R.v (p i)) (U *ᵥ d) = 0 :=
      (mul_eq_zero.mp e).resolve_left (star_ne_zero.mpr nz)
    rw [Q.measure]
    change Quartet.q * overlap (R.v (p i)) (U *ᵥ d) = 0
    rw [hit, mul_zero]
  have e := Q.reconstruct (U *ᵥ v) (U *ᵥ d)
  rw [iso, vanished] at e
  simp only [overlap, dotProduct_zero, Pi.zero_apply, sum_const_zero, mul_zero, sub_zero] at e
  exact (mul_eq_zero.mp e).resolve_left Quartet.c_ne

/-- Column separation on the very quartet supplied by the eigenvector. -/
theorem flip_quartet (B : Finset Label) (size : B.card = 4) (f : Label → ℂ)
    (flat : ∀ i ∈ B, Complex.normSq (f i) = 1)
    (eig : ∀ i ∈ B, ∑ j ∈ B.erase i, 5 * S.signGram i j ^ 2 * f j = 3 * f i)
    {a b : Label} (ab : a ≠ b) (t : ℂ)
    (r : ∀ i ∈ B, S.signGram i a = t * S.signGram i b) : False := by
  obtain ⟨p, inj, mem, real⟩ := S.flip_four_labels B size f flat eig
  have orth (i : Fin 4) : overlap (S.v (p i)) (S.v a - t • S.v b) = 0 := by
    rw [overlap, dotProduct_sub, dotProduct_smul, smul_eq_mul, sub_eq_zero]
    exact r _ (mem i)
  have all (k : Label) : S.signGram k a = t * S.signGram k b := by
    have z := S.real_quartet_detects p inj real _ orth (S.v k)
    rw [overlap, dotProduct_sub, dotProduct_smul, smul_eq_mul, sub_eq_zero] at z
    exact z
  have bad : S.signGram a b * S.signGram b a = 1/5 :=
    (S.overlap_reciprocal a b).trans (if_neg ab)
  rw [all b, show S.signGram b b = 1 from S.unit b, mul_one, mul_comm, ← all a,
    show S.signGram a a = 1 from S.unit a] at bad
  norm_num at bad

end Sic4.SIC

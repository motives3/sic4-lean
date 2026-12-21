import Sic4.InvolutionCross

/-! The cross-class graph is a complete bipartite graph minus a matching.
An edge records two nonzero component inner products. -/

noncomputable section
namespace Sic4.SIC
open Matrix Finset
open scoped Matrix

variable (S : SIC) {W : Mat} {σ : Equiv.Perm Label}

def phaseEdge (W : Mat) (i j : Label) : Prop :=
  S.component W 1 i j ≠ 0 ∧ S.component W (-1) i j ≠ 0

theorem phaseEdge_symm (d : S.InvolutionData W σ) (i j : Label) :
    S.phaseEdge W i j → S.phaseEdge W j i := by
  have adj (δ : ℂ) (hd : δ^2 = 1) : star (S.component W δ j i) = S.component W δ i j := by
    have hh := (d.planes δ hd).1
    rw [component, component, overlap, overlap, ← star_dotProduct, star_mulVec,
      hh, ← dotProduct_mulVec]
  intro h
  constructor
  · intro z
    apply h.1
    rw [← adj 1 (by norm_num), z, star_zero]
  · intro z
    apply h.2
    rw [← adj (-1) (by norm_num), z, star_zero]

private theorem missing_endpoint (d : S.InvolutionData W σ)
    (ε : ℂ) (he : ε^2 = 1) {i j : Label}
    (hi : i ∈ S.pairReps W σ rootFive ε) (hj : j ∈ S.pairReps W σ rootFive (-ε))
    (h : ¬ S.phaseEdge W i j) :
    S.planeOverlap W ε (-ε) ε i j = 0 ∨ S.planeOverlap W ε (-ε) ε i j = 1 := by
  have eq := S.cross_complement d ε he hi hj
  have zero : S.planeOverlap W ε (-ε) 1 i j = 0 ∨
      S.planeOverlap W ε (-ε) (-1) i j = 0 := by
    by_cases hz : S.component W 1 i j = 0
    · left
      rw [S.planeOverlap_component d ε (-ε) 1 (by norm_num), hz, map_zero,
        Complex.ofReal_zero, mul_zero]
    · have h' : S.component W (-1) i j = 0 := by by_contra ht; exact h ⟨hz, ht⟩
      right
      rw [S.planeOverlap_component d ε (-ε) (-1) (by norm_num), h', map_zero,
        Complex.ofReal_zero, mul_zero]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (he.trans (one_pow 2).symm) with rfl | rfl
  · rcases zero with z | z
    · exact Or.inl z
    · rw [z, add_zero] at eq
      exact Or.inr eq
  · rcases zero with z | z
    · rw [z, zero_add] at eq
      exact Or.inr eq
    · exact Or.inl z

theorem missing_matching (d : S.InvolutionData W σ)
    (ε : ℂ) (he : ε^2 = 1) {i j k : Label}
    (hi : i ∈ S.pairReps W σ rootFive ε) (hk : k ∈ S.pairReps W σ rootFive ε)
    (hj : j ∈ S.pairReps W σ rootFive (-ε))
    (hij : ¬ S.phaseEdge W i j) (hkj : ¬ S.phaseEdge W k j) : i = k := by
  by_contra ne
  have he' : (-ε)^2 = 1 := by rw [neg_sq, he]
  have a := S.planeOverlap_endpoint d _ _ _ he he' he hi hj
    (S.missing_endpoint d ε he hi hj hij)
  have c := S.planeOverlap_endpoint d _ _ _ he he' he hk hj
    (S.missing_endpoint d ε he hk hj hkj)
  let E := eigHalf W ε
  let B := S.compressed E (halfMass rootFive (-ε) ε) j
  let A := S.compressed E (halfMass rootFive ε ε)
  have ee : E * E = E := (d.planes ε he).2.2.2
  have eb : E * B = B := by
    unfold B compressed
    rw [mul_smul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ee]
  have be : B * E = B := by
    unfold B compressed
    rw [smul_mul_assoc, Matrix.mul_assoc _ E E, ee]
  obtain ⟨_, tr, _, idem⟩ := (d.quartets (-ε) ε he' he).2.2.1 j hj
  have idB : B * B = B := idem
  have zero : (E-B)*B = 0 := by rw [sub_mul, eb, idB, sub_self]
  have zero' : B*(E-B) = 0 := by rw [mul_sub, be, idB, sub_self]
  obtain ⟨lo, up⟩ := S.heavy_overlap d ε he ne hi hk
  change 0 < (A i * A k).trace.re at lo
  change (A i * A k).trace.re < 1 at up
  change A i = B ∨ A i = E-B at a
  change A k = B ∨ A k = E-B at c
  have diff : A i ≠ A k := by
    intro eq
    obtain ⟨_, trk, _, idk⟩ := (d.quartets ε ε he he).2.2.1 k hk
    rw [eq, idk, trk, Complex.one_re] at up
    exact lt_irrefl _ up
  rcases a with a | a <;> rcases c with c | c
  · exact diff (a.trans c.symm)
  · rw [a, c, zero', trace_zero, Complex.zero_re] at lo
    exact lt_irrefl _ lo
  · rw [a, c, zero, trace_zero, Complex.zero_re] at lo
    exact lt_irrefl _ lo
  · exact diff (a.trans c.symm)

end Sic4.SIC

import Sic4.SixKernel
import Sic4.SixResidual

/-! A determinant with two fixed rows on the left has degree two
in the conjugate of the variable vector. -/
noncomputable section
namespace Sic4.Six
open Matrix Finset
open scoped Matrix

private def doubleLeft (A : Forms) (a b z x : Vec) : Block :=
  ((block A x z).updateRow r (left a)).updateRow s (left b)

private theorem left_factors (A : Forms) (a b z : Vec) (σ : Equiv.Perm I) :
    ∃ (k : ℂ) (u v : Vec), ∀ x : Vec,
      (∏ i, doubleLeft A a b z x (σ i) i) = k * (star x ⬝ᵥ u) * (star x ⬝ᵥ v) := by
  let M := doubleLeft A a b z
  by_cases hit : ∃ i : Fin 4, σ (Sum.inr i) = r ∨ σ (Sum.inr i) = s
  · obtain ⟨i,hi⟩ := hit
    refine ⟨0, 0, 0, ?_⟩
    intro x
    rw [zero_mul, zero_mul]
    apply prod_eq_zero (mem_univ (Sum.inr i))
    unfold doubleLeft
    rcases hi with h | h
    · rw [h, updateRow_ne rs, updateRow_self]
      rfl
    · rw [h, updateRow_self]
      rfl
  push_neg at hit
  have far (x : Vec) (i : Fin 4) :
      M x (σ (Sum.inr i)) (Sum.inr i) = (A (σ (Sum.inr i)) *ᵥ z) i := by
    dsimp only [M, doubleLeft]
    rw [updateRow_ne (hit i).2, updateRow_ne (hit i).1]
    rfl
  have pre (t : I) (ht : t = r ∨ t = s) : ∃ i : Fin 4, σ (Sum.inl i) = t := by
    obtain ⟨j,hj⟩ := σ.surjective t
    cases j with
    | inl i => exact ⟨i,hj⟩
    | inr i =>
      rcases ht with h | h
      · exact ((hit i).1 (hj.trans h)).elim
      · exact ((hit i).2 (hj.trans h)).elim
  obtain ⟨i,hi⟩ := pre r (Or.inl rfl)
  obtain ⟨j,hj⟩ := pre s (Or.inr rfl)
  have ji : j ≠ i := fun e => rs (hi.symm.trans (e ▸ hj))
  have mj : j ∈ univ.erase i := mem_erase.mpr ⟨ji, mem_univ _⟩
  let other := (univ.erase i).erase j
  have card : other.card = 2 := by
    rw [show other = (univ.erase i).erase j by rfl, card_erase_of_mem mj,
      card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin]
  obtain ⟨p,q,pq,rest⟩ := card_eq_two.mp card
  let col (l : Fin 4) : Vec := fun t => A (σ (Sum.inl l)) t l
  have entry (x : Vec) (l : Fin 4) (hl : l ∈ other) :
      M x (σ (Sum.inl l)) (Sum.inl l) = star x ⬝ᵥ col l := by
    have ns : σ (Sum.inl l) ≠ s := by
      rw [← hj, ne_eq, σ.injective.eq_iff, Sum.inl.injEq]
      exact (mem_erase.mp hl).1
    have nr : σ (Sum.inl l) ≠ r := by
      rw [← hi, ne_eq, σ.injective.eq_iff, Sum.inl.injEq]
      exact (mem_erase.mp (mem_erase.mp hl).2).1
    dsimp only [M, doubleLeft]
    rw [updateRow_ne ns, updateRow_ne nr]
    rfl
  let k := a i * b j * ∏ t : Fin 4, (A (σ (Sum.inr t)) *ᵥ z) t
  refine ⟨k, col p, col q, ?_⟩
  intro x
  have first : M x (σ (Sum.inl i)) (Sum.inl i) = a i := by
    dsimp only [M, doubleLeft]
    rw [hi, updateRow_ne rs, updateRow_self]
    rfl
  have second : M x (σ (Sum.inl j)) (Sum.inl j) = b j := by
    dsimp only [M, doubleLeft]
    rw [hj, updateRow_self]
    rfl
  let f (l : Fin 4) := M x (σ (Sum.inl l)) (Sum.inl l)
  have prod : (∏ l, f l) = (star x ⬝ᵥ col p) * (star x ⬝ᵥ col q) * b j * a i := by
    rw [← prod_erase_mul _ f (mem_univ i), ← prod_erase_mul _ f mj, show (univ.erase i).erase j = {p, q} from rest, prod_pair pq]
    dsimp only [f]
    rw [first, second, entry x p (by rw [rest]; simp), entry x q (by rw [rest]; simp)]
  change (∏ l, M x (σ l) l) = _
  rw [Fintype.prod_sum_type]
  simp_rw [far]
  change (∏ l, f l) * _ = _
  rw [prod]
  dsimp only [k]
  ring

private theorem mixed_generic {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : Vec → Matrix ι ι ℂ) (r s : ι) (a b : ι → ℂ)
    (D : Matrix ι ι ℂ → ι → ι → (ι → ℂ) → (ι → ℂ) → ℂ)
    (expand : ∀ N i j l t, D N i j l t = ((N.updateRow i l).updateRow j t).det)
    (S T : SIC) (c d : Vec)
    (factors : ∀ σ : Equiv.Perm ι, ∃ (k : ℂ) (u v : Vec), ∀ x : Vec,
      (∏ i, ((M x).updateRow r a).updateRow s b (σ i) i) = k * (star x ⬝ᵥ u) * (star x ⬝ᵥ v)) :
    (∑ i ∈ (S.common T)ᶜ, (c ⬝ᵥ S.v i) * (d ⬝ᵥ S.v i) * D (M (S.v i)) r s a b) =
    ∑ i ∈ (T.common S)ᶜ, (c ⬝ᵥ T.v i) * (d ⬝ᵥ T.v i) * D (M (T.v i)) r s a b := by
  simp only [expand, Matrix.det_apply', Finset.mul_sum]
  conv_lhs => rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun σ _ => ?_
  obtain ⟨k,u,v,h⟩ := factors σ
  have term (x : Vec) :
      (c ⬝ᵥ x) * (d ⬝ᵥ x) * (((Equiv.Perm.sign σ : ℤ) : ℂ) *
        ∏ i, ((M x).updateRow r a).updateRow s b (σ i) i) =
      (((Equiv.Perm.sign σ : ℤ) : ℂ) * k) *
        ((c ⬝ᵥ x) * (d ⬝ᵥ x) * (star x ⬝ᵥ u) * (star x ⬝ᵥ v)) := by
    rw [h]
    ring
  simp only [term, ← Finset.mul_sum, S.residual_two_design T c d u v]

/-- The mixed determinant moments of the two residual lists coincide. -/
theorem mixed_second (A : Forms) (S T : SIC) (a b c d z : Vec) :
    (∑ i ∈ (S.common T)ᶜ, (c ⬝ᵥ S.v i) * (d ⬝ᵥ S.v i) *
      pair (block A (S.v i) z) r s (left a) (left b)) =
    ∑ i ∈ (T.common S)ᶜ, (c ⬝ᵥ T.v i) * (d ⬝ᵥ T.v i) *
      pair (block A (T.v i) z) r s (left a) (left b) := by
  exact mixed_generic (fun x => block A x z) r s (left a) (left b) pair
    (fun _ _ _ _ _ => rfl) S T c d (left_factors A a b z)

end Sic4.Six

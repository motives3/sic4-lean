import Sic4.SixKernel
import Sic4.SixColumns

/-! Cubic variation of the bordered evaluation term. -/

noncomputable section
namespace Sic4.Six

open Matrix

/-- Transport the determinant across the identity on the two index blocks
without unfolding its permutation expansion. -/
private theorem det_bridge (M : Block) :
    M.det = (show Matrix (Fin 4 ⊕ Fin 4) (Fin 4 ⊕ Fin 4) ℂ from M).det := by
  let e : (Fin 4 ⊕ Fin 4) ≃ I := Equiv.refl _
  have equ : M.submatrix e e = (show Matrix (Fin 4 ⊕ Fin 4) (Fin 4 ⊕ Fin 4) ℂ from M) := by
    rfl
  exact (Matrix.det_submatrix_equiv_self e M).symm.trans (congrArg Matrix.det equ)

private theorem term_det (A : Forms) (a b c z x : Vec) :
    term A a b c z x = (b ⬝ᵥ x) * (c ⬝ᵥ x) *
      (show Matrix (Fin 4 ⊕ Fin 4) (Fin 4 ⊕ Fin 4) ℂ from
        ((block A x z).updateRow r (left a)).updateRow s (right x)).det :=
  congrArg ((b ⬝ᵥ x) * (c ⬝ᵥ x) * ·)
    (det_bridge (((block A x z).updateRow r (left a)).updateRow s (right x)))

private theorem scale_cubic {α : Type} (D : α → ℂ) (m t p q : ℂ) (a b c d e : α)
    (ab : a = b) (bc : D b = D c + t * p + t ^ 2 * q + t ^ 3 * D d) (de : d = e) :
    m * D a = m * D c + t * (m * p) + t ^ 2 * (m * q) + t ^ 3 * (m * D e) := by
  rw [ab, bc, de]
  ring

/-- Along any affine line in the fourth vector argument the evaluation
is cubic, with leading coefficient given by the direction vector. -/
theorem term_cubic (A : Forms) (a b c z w x : Vec) :
    ∃ p q : ℂ, ∀ t : ℂ, term A a b c (z + t • w) x =
      term A a b c z x + t * p + t ^ 2 * q + t ^ 3 * term A a b c w x := by
  let B (u : Vec) : Matrix (Fin 4 ⊕ Fin 4) (Fin 4 ⊕ Fin 4) ℂ :=
    ((block A x u).updateRow r (left a)).updateRow s (right x)
  have zero (k : Fin 4) : B z s (Sum.inl k) = 0 := by
    unfold B
    rw [updateRow_self]
    rfl
  have fixed (u v : Vec) (i : Fin 4 ⊕ Fin 4) (k : Fin 4) :
      B u i (Sum.inl k) = B v i (Sum.inl k) := by
    unfold B
    by_cases h : i = s
    · subst i
      rw [updateRow_self, updateRow_self]
    rw [updateRow_ne h, updateRow_ne h]
    by_cases g : i = r
    · subst i
      rw [updateRow_self, updateRow_self]
    rw [updateRow_ne g, updateRow_ne g]
    rfl
  have constant (u v : Vec) : B u s = B v s := by
    unfold B
    rw [updateRow_self, updateRow_self]
  have vary (t : ℂ) (i : Fin 4 ⊕ Fin 4) (hi : i ≠ s) (k : Fin 4) :
      B (z + t • w) i (Sum.inr k) = B z i (Sum.inr k) + t * B w i (Sum.inr k) := by
    unfold B
    simp only [updateRow_ne hi]
    by_cases ir : i = r
    · subst i
      simp [left]
    simp only [updateRow_ne ir, block, Matrix.of_apply, Sum.elim_inr, mulVec_add,
      mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  obtain ⟨p, q, eq⟩ := det_cubic (B z) (B w) s zero
  have top : (Matrix.of fun i j =>
      Sum.elim (fun k : Fin 4 => B z i (Sum.inl k))
        (fun k : Fin 4 => if i = s then B z s (Sum.inr k) else B w i (Sum.inr k)) j) =
      B w := by
    ext i j
    cases j with
    | inl k => exact fixed z w i k
    | inr k =>
      rw [Matrix.of_apply, Sum.elim_inr]
      split
      · subst i
        rw [constant z w]
      · rfl
  refine ⟨(b ⬝ᵥ x) * (c ⬝ᵥ x) * p, (b ⬝ᵥ x) * (c ⬝ᵥ x) * q, ?_⟩
  intro t
  have changed : (Matrix.of fun i j =>
      Sum.elim (fun k : Fin 4 => B z i (Sum.inl k))
        (fun k : Fin 4 => if i = s then B z s (Sum.inr k)
          else B z i (Sum.inr k) + t * B w i (Sum.inr k)) j) = B (z + t • w) := by
    ext i j
    cases j with
    | inl k => exact fixed z _ i k
    | inr k =>
      rw [Matrix.of_apply, Sum.elim_inr]
      split
      · subst i
        rw [constant z (z + t • w)]
      · exact (vary t i ‹i ≠ s› k).symm
  have h := scale_cubic Matrix.det ((b ⬝ᵥ x) * (c ⬝ᵥ x)) t p q (B (z + t • w)) _ (B z) _ (B w)
    changed.symm (eq t) top
  have scalar (v : Vec) : term A a b c v x = (b ⬝ᵥ x) * (c ⬝ᵥ x) * (B v).det := by
    exact (term_det A a b c v x).trans
      (congrArg (fun M : Matrix (Fin 4 ⊕ Fin 4) (Fin 4 ⊕ Fin 4) ℂ =>
        (b ⬝ᵥ x) * (c ⬝ᵥ x) * M.det)
        (show ((block A x v).updateRow r (left a)).updateRow s (right x) = B v by rfl))
  rw [scalar, scalar, scalar]
  exact h

end Sic4.Six

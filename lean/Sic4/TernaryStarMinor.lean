import Sic4.TernaryLocal
import Mathlib.Data.List.FinRange

/-! The order-five equations on words supported on a star. -/

noncomputable section
namespace Sic4.SIC
open Finset

/-- If every word with nonzero value has a common source or a common
target, all the signed order-five sums vanish. -/
theorem star_minor (g : List Letter → ZMod 3)
    (per : ∀ w v, w.Perm v → g w = g v)
    (star : ∀ w, g w ≠ 0 → (∃ i : Label, ∀ e ∈ w, e.1 = i) ∨ ∃ j : Label, ∀ e ∈ w, e.2 = j)
    (p q : Fin 5 → Label) (w : List Letter) :
    ∑ σ : Equiv.Perm (Fin 5), ((Equiv.Perm.sign σ : ℤ) : ZMod 3) *
      g (minorWord p q σ ++ w) = 0 := by
  by_cases allzero : ∀ τ, g (minorWord p q τ ++ w) = 0
  · simp [allzero]
  push_neg at allzero
  obtain ⟨τ, hτ⟩ := allzero
  have mem (k : Fin 5) : (p (τ k), q k) ∈ minorWord p q τ ++ w :=
    List.mem_append_left _ (List.mem_ofFn.mpr ⟨k, rfl⟩)
  have same (σ : Equiv.Perm (Fin 5)) : (minorWord p q σ).Perm (minorWord p q τ) := by
    rcases star _ hτ with ⟨i, hi⟩ | ⟨j, hj⟩
    · have hp : p = fun _ => i := by
        funext k
        obtain ⟨l, rfl⟩ := τ.surjective k
        exact hi _ (mem l)
      rw [hp]
      exact List.Perm.refl _
    · have hq : q = fun _ => j := funext fun k => hj _ (mem k)
      rw [hq]
      let u := fun k => (p k, j)
      exact (σ.ofFn_comp_perm u).trans (τ.ofFn_comp_perm u).symm
  have constant (σ : Equiv.Perm (Fin 5)) :
      g (minorWord p q σ ++ w) = g (minorWord p q τ ++ w) :=
    per _ _ ((same σ).append_right w)
  have cancel : (∑ σ : Equiv.Perm (Fin 5), ((Equiv.Perm.sign σ : ℤ) : ZMod 3)) = 0 := by
    let J : Matrix (Fin 5) (Fin 5) (ZMod 3) := Matrix.of fun _ _ => 1
    have zero : J.det = 0 :=
      Matrix.det_zero_of_row_eq (by decide : (0 : Fin 5) ≠ 1) rfl
    simpa [Matrix.det_apply', J] using zero
  calc
    _ = ∑ σ : Equiv.Perm (Fin 5), ((Equiv.Perm.sign σ : ℤ) : ZMod 3) *
          g (minorWord p q τ ++ w) :=
      sum_congr rfl fun σ _ => congrArg (_ * ·) (constant σ)
    _ = 0 := by rw [← sum_mul, cancel, zero_mul]

end Sic4.SIC

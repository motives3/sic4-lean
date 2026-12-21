import Sic4.DyadFrame

namespace Sic4.DyadSplit.Frame
open Matrix

variable {ι F : Type} [Field F] {N : Matrix ι ι F} (f : Frame N)

/-- The entry at a triangle edge separates a uniform bypass line
from the span of all dyads outside that bypass set. -/
theorem split_of_uniform (i : Fin 3) (a : (f.bypass i).Nonempty)
    (uni : ∀ x ∈ f.bypass i, ∀ y ∈ f.bypass i, ∃ d : F, atom N x = d • atom N y) :
    Splits N := by
  have out : f.t i ∈ (f.bypass i)ᶜ := fun hx => hx.2 ((f.b _ _).trans (f.diag _))
  refine ⟨f.bypass i, (f.bypass i)ᶜ, Set.union_compl_self _, a, ⟨_,out⟩, ?_⟩
  have detect (x : ι) : x ∈ f.bypass i ↔ atom N x (f.t i) (f.t (i+1)) ≠ 0 := by
    change f.A x i ≠ 0 ∧ f.B x i ≠ 0 ↔ N (f.t i) x * N x (f.t (i+1)) ≠ 0
    rw [f.a, f.b, div_ne_zero_iff, mul_ne_zero_iff, and_iff_left (f.arc i), and_comm]
  have vanish (M) (hm : M ∈ space N (f.bypass i)ᶜ) : M (f.t i) (f.t (i+1)) = 0 := by
    unfold space at hm
    induction hm using Submodule.span_induction with
    | mem _ hx =>
      obtain ⟨x,hx,rfl⟩ := hx
      exact by_contra fun ne => hx ((detect x).mpr ne)
    | zero => rfl
    | add _ _ _ _ h₁ h₂ => rw [Matrix.add_apply, h₁, h₂, add_zero]
    | smul _ _ _ h => rw [Matrix.smul_apply, h, smul_zero]
  obtain ⟨y,hy⟩ := a
  have line : space N (f.bypass i) ≤ Submodule.span F {atom N y} := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨d,e⟩ := uni x hx y hy
    exact Submodule.mem_span_singleton.mpr ⟨d,e.symm⟩
  apply Submodule.disjoint_def.mpr
  intro M hm hn
  obtain ⟨d,rfl⟩ := Submodule.mem_span_singleton.mp (line hm)
  have z := vanish _ hn
  rw [Matrix.smul_apply, smul_eq_mul] at z
  rw [(mul_eq_zero.mp z).resolve_right ((detect y).mp hy), zero_smul]

end Sic4.DyadSplit.Frame

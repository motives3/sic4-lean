import Sic4.FiveSurjection
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

/-! The eleven exterior evaluations and the boundary value give twelve
coordinates. Modulo evaluations of linear forms, at least eight remain. -/
noncomputable section
namespace Sic4.Five
open Matrix Sic4.Six Finset
open scoped Matrix

private theorem eight_tests {ι : Type} [Fintype ι] (size : Fintype.card ι = 12)
    (u : ι → Vec) :
    ∃ V : Fin 8 → ι → ℂ, ∀ (c : Fin 8 → ℂ) (L : Vec →ₗ[ℂ] ℂ),
      (∀ i, (∑ j, c j * V j i) = L (u i)) → c = 0 := by
  classical
  let E : (Vec →ₗ[ℂ] ℂ) →ₗ[ℂ] (ι → ℂ) :=
    { toFun := fun L i => L (u i)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let R := LinearMap.range E
  let Q := (ι → ℂ) ⧸ R
  have n : Module.finrank ℂ ↥R ≤ 4 := by
    refine E.finrank_range_le.trans_eq ?_
    rw [Module.finrank_linearMap_self]
    simp [Vec]
  have m : Module.finrank ℂ Q + Module.finrank ℂ ↥R = 12 :=
    R.finrank_quotient_add_finrank.trans ((Module.finrank_pi ℂ).trans size)
  have bd : Fintype.card (Fin 8) ≤ Fintype.card (Fin (Module.finrank ℂ Q)) := by
    simp only [Fintype.card_fin]
    omega
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le bd
  let b := Module.finBasis ℂ Q
  choose V lift using fun j => R.mkQ_surjective (b (e j))
  refine ⟨V, ?_⟩
  intro c L h
  have mem : (∑ j, c j • V j) ∈ R := by
    refine ⟨L, ?_⟩
    funext i
    simpa only [E, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul] using (h i).symm
  have vanish : R.mkQ (∑ j, c j • V j) = 0 :=
    (Submodule.Quotient.mk_eq_zero R).mpr mem
  simp only [map_sum, map_smul, lift] at vanish
  funext j
  exact Fintype.linearIndependent_iff.mp (b.linearIndependent.comp e e.injective) c vanish j

theorem certificate_direct (S : SIC) (t : I → Label)
    (count : (base t).card = 5) (z w : Vec) (h : onto S t z w) :
    certificate S t z w := by
  classical
  let C := (base t)ᶜ
  have size : Fintype.card (Option C) = 12 := by
    rw [Fintype.card_option, Fintype.card_coe]
    dsimp only [C]
    rw [card_compl, count, Fintype.card_fin]
  let u : Option C → Vec := fun i =>
    match i with
    | none => -z
    | some x => S.v x.val
  obtain ⟨V,ind⟩ := eight_tests size u
  let y (j : Fin 8) (i : Label) : ℂ :=
    if hi : i ∈ C then V j (some ⟨i,hi⟩) else 0
  choose N l val bd jetEq bz using fun j => h (y j) (V j none)
  refine ⟨N,val,bd,?_⟩
  intro c L lz agree
  let F : Vec →ₗ[ℂ] ℂ := ∑ j, c j • l j
  have eval (x : Vec) : F x = ∑ j, c j * l j x := by
    simp only [F, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  apply ind c (L - F)
  intro i
  cases i with
  | none =>
    change _ = (L - F) (-z)
    rw [map_neg, LinearMap.sub_apply, lz, zero_sub, neg_neg, eval]
    simp only [bz]
  | some i =>
    change _ = (L - F) (S.v i.val)
    rw [LinearMap.sub_apply, ← agree i.val i.property, eval, ← sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [← mul_sub, jetEq j i.val i.property]
    simp [y, i.property]

end Sic4.Five

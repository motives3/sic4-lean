import Sic4.FlipPower

/-! A single radical over a field containing the roots of unity.
The degree may be a proper divisor of the exponent. -/
noncomputable section
namespace Sic4.SIC
open IntermediateField Polynomial

private theorem radical_galois (F : Subfield ℂ) (z : ℂ) {n : ℕ} (hn : 0 < n)
    (nz : z ≠ 0) (power : z ^ n ∈ F) (roots : ∀ w : ℂ, w ^ n = 1 → w ∈ F) :
    IsGalois F (adjoin F ({z} : Set ℂ)) := by
  let c : F := ⟨z ^ n,power⟩
  let p : Polynomial F := X ^ n - C c
  have mon : p.Monic := monic_X_pow_sub_C _ (Nat.ne_of_gt hn)
  have eq (y : ℂ) : aeval y p = y ^ n - z ^ n := by
    unfold p
    rw [map_sub, map_pow, aeval_X, aeval_C]
    rfl
  have fields : adjoin F ({z} : Set ℂ) = adjoin F (p.rootSet ℂ) := by
    apply le_antisymm
    · apply adjoin_le_iff.mpr
      rintro y (rfl : y = z)
      exact subset_adjoin F _ (mem_rootSet.mpr ⟨mon.ne_zero,by rw [eq,sub_self]⟩)
    · apply adjoin_le_iff.mpr
      intro y hy
      have py := (mem_rootSet.mp hy).2
      rw [eq,sub_eq_zero] at py
      have m := roots (y/z) (by rw [div_pow,py,div_self (pow_ne_zero _ nz)])
      have h := (adjoin F ({z} : Set ℂ)).algebraMap_mem (⟨y/z,m⟩ : F)
      have v : y / z * z ∈ adjoin F ({z} : Set ℂ) :=
        mul_mem h (mem_adjoin_simple_self _ _)
      rwa [div_mul_cancel₀ _ nz] at v
  rw [fields]
  letI : IsSplittingField F (adjoin F (p.rootSet ℂ)) p :=
    adjoin_rootSet_isSplittingField (IsAlgClosed.splits_codomain p)
  letI := Normal.of_isSplittingField (E := adjoin F (p.rootSet ℂ)) p
  exact isGalois_iff.mpr ⟨inferInstance,inferInstance⟩

private theorem radical_cyclic (F : Subfield ℂ) (z : ℂ) {n : ℕ} (hn : 0 < n)
    (nz : z ≠ 0) (power : z ^ n ∈ F) (roots : ∀ w : ℂ, w ^ n = 1 → w ∈ F)
    (fin : Module.Finite F (adjoin F ({z} : Set ℂ))) :
    let L := adjoin F ({z} : Set ℂ)
    IsGalois F L ∧ IsCyclic (L ≃ₐ[F] L) ∧ Module.finrank F L ∣ n := by
  intro L
  letI : Module.Finite F L := fin
  letI : IsGalois F L := radical_galois F z hn nz power roots
  let α : L := ⟨z,mem_adjoin_simple_self F z⟩
  let q (σ : L ≃ₐ[F] L) := (σ α : ℂ) / z
  have root (σ : L ≃ₐ[F] L) : q σ ^ n = 1 := by
    have e : α ^ n = algebraMap F L ⟨z ^ n,power⟩ := by
      apply Subtype.ext
      rw [IntermediateField.coe_pow]
      rfl
    unfold q
    rw [div_pow, ← IntermediateField.coe_pow, ← map_pow, e, σ.commutes]
    exact div_self (pow_ne_zero _ nz)
  have commute (σ τ : L ≃ₐ[F] L) : (σ (τ α) : ℂ) = q τ * (σ α : ℂ) := by
    let r : F := ⟨q τ,roots _ (root τ)⟩
    have e : τ α = algebraMap F L r * α := by
      apply Subtype.ext
      change (τ α : ℂ) = (τ α : ℂ) / z * z
      rw [div_mul_cancel₀ _ nz]
    rw [e,map_mul,σ.commutes]
    rfl
  let m : (L ≃ₐ[F] L) →* ℂ := {
    toFun := q
    map_one' := div_self nz
    map_mul' := by
      intro σ τ
      change ((σ (τ α) : L) : ℂ) / z = q σ * q τ
      rw [commute, mul_div_assoc, mul_comm]
  }
  have inj : Function.Injective m := by
    intro σ τ h
    have e : σ α = τ α := Subtype.ext ((div_left_inj' nz).mp h)
    apply AlgEquiv.coe_algHom_injective
    apply adjoin_algHom_ext F
    rintro y (rfl : y = z)
    exact e
  letI : IsCyclic (L ≃ₐ[F] L) := isCyclic_of_subgroup_isDomain m inj
  refine ⟨inferInstance,inferInstance,?_⟩
  obtain ⟨σ,e⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := L ≃ₐ[F] L)
  rw [← IsGalois.card_aut_eq_finrank F L, ← e]
  apply orderOf_dvd_of_pow_eq_one
  apply inj
  rw [map_pow,map_one]
  exact root σ

/-- Adjoining all oriented triples to an edge-product field containing
the sixteenth roots of unity gives a cyclic Galois extension. -/
theorem edge_cyclic (S : SIC) (F : Subfield ℂ) (roots : ∀ z : ℂ, z ^ 16 = 1 → z ∈ F)
    (edge : ∀ i j, i ≠ j → S.edgePhaseProduct i j ∈ F) :
    let L := adjoin F (S.orientedField : Set ℂ)
    IsGalois F L ∧ IsCyclic (L ≃ₐ[F] L) ∧ Module.finrank F L ∣ 16 := by
  obtain ⟨i,_,pow,e⟩ := S.one_radical (a := 0) (b := 1) (by decide) F roots edge
  have fin := (S.power_degree F roots edge).1
  dsimp only
  rw [e] at fin ⊢
  exact radical_cyclic F _ (by decide : 0 < 16) (S.triple_nz _ _ _) pow roots fin

end Sic4.SIC

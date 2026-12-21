import Sic4.ValuativeFiniteness
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
Extending the ambient valued field preserves a pole, the rational coefficient
map and the chosen normalized Gram row. Thus the no-pole criterion only needs
to be checked on algebraically closed fields.
-/

namespace Sic4.SIC

open Matrix

/-- A local extension of a valuation ring detects membership in the original field.
The ring homomorphism in the conclusion transports the coefficient field. -/
theorem valuation_extension {K L : Type} [Field K] [Field L]
    (V : ValuationSubring K) (f : K →+* L) :
    ∃ (W : ValuationSubring L) (g : V →+* W),
      (∀ y : V, (g y : L) = f y) ∧ ∀ x : K, f x ∈ W ↔ x ∈ V := by
  let t : V →+* L := f.comp V.toSubring.subtype
  obtain ⟨W, hW, hl⟩ := IsLocalRing.exists_factor_valuationRing t
  let g : V →+* W := t.codRestrict W.toSubring hW
  refine ⟨W, g, fun _ => rfl, fun x => ⟨?_, fun hx => hW ⟨x, hx⟩⟩⟩
  intro hfx
  by_contra hx
  have hn : x ≠ 0 := by
    intro he
    exact hx (he.symm ▸ V.zero_mem)
  let a : V := ⟨x⁻¹, (V.mem_or_inv_mem x).resolve_left hx⟩
  have hu : IsUnit (g a) := by
    refine isUnit_iff_exists_inv.mpr ⟨⟨f x, hfx⟩, Subtype.ext ?_⟩
    change f (x⁻¹) * f x = 1
    rw [← map_mul, inv_mul_cancel₀ hn, map_one]
  obtain ⟨y, hy⟩ := isUnit_iff_exists_inv.mp (IsUnit.of_map g a hu)
  have he : x⁻¹ * (y : K) = 1 := congrArg Subtype.val hy
  have eq : x = (y : K) := by simpa using inv_eq_of_mul_eq_one_right he
  exact hx (eq.symm ▸ y.property)

/-- The reciprocal dyad equations and every Gram entry extend along a field map. -/
theorem reciprocal_extension {K L : Type} [Field K] [Field L]
    (R : Reciprocal K (1/5)) (f : K →+* L) :
    ∃ T : Reciprocal L (1/5), ∀ i j, T.gram i j = f (R.gram i j) := by
  let u := fun i k => f (R.u i k)
  let v := fun i k => f (R.v i k)
  have hg (i j : Label) : v i ⬝ᵥ u j = f (R.gram i j) := by
    simp only [Reciprocal.gram, dotProduct, u, v, map_sum, map_mul]
  have hc : f (1/5) = 1/5 := by rw [map_div₀, map_one, map_ofNat]
  have hu (i : Label) : v i ⬝ᵥ u i = 1 := by
    rw [hg, Reciprocal.gram, R.unit, map_one]
  have he (i j : Label) (hn : i ≠ j) : (v i ⬝ᵥ u j) * (v j ⬝ᵥ u i) = 1/5 := by
    rw [hg, hg, ← map_mul, Reciprocal.gram, Reciprocal.gram, R.angle i j hn, hc]
  have hn : (1 : L) / 5 ≠ 1 := by
    rw [← hc, ← map_one f]
    exact f.injective.ne R.ne
  exact ⟨⟨u, v, hu, he, hn⟩, hg⟩

/-- Any failure of shape integrality survives passage to an algebraic closure. -/
theorem noPole_of_closed {a : Label}
    (h : ∀ (K : Type) [Field K] [IsAlgClosed K] (V : ValuationSubring K)
      (_ : ℚ →+* V) (R : Reciprocal K (1/5)),
      (∀ i, R.gram a i = 1) → ∀ i j, R.gram i j ∈ V) :
    NoShapePole a := by
  intro K _ V c R ha i j
  let f := algebraMap K (AlgebraicClosure K)
  obtain ⟨W, g, _, hm⟩ := valuation_extension V f
  obtain ⟨T, hg⟩ := reciprocal_extension R f
  have ht (r : Label) : T.gram a r = 1 := by rw [hg, ha r, map_one]
  apply (hm _).mp
  rw [← hg]
  exact h (AlgebraicClosure K) W (g.comp c) T ht i j

end Sic4.SIC

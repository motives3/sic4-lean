import Sic4.ValuativeFiniteness
import Mathlib.Algebra.CharP.Basic
import Mathlib.RingTheory.LocalRing.ResidueField.Basic

namespace Sic4.SIC

open IsLocalRing

/-- Every field of characteristic zero admits a valuation whose residue
field has characteristic three. The valuation ring dominates ℤ localized
at the prime (3). -/
theorem exists_place_three (K : Type) [Field K] [CharZero K] :
    ∃ V : ValuationSubring K, CharP (ResidueField V) 3 := by
  have three : ¬ IsUnit (3 : ℤ) := by norm_num [Int.isUnit_iff]
  obtain ⟨p,hp,le⟩ := Ideal.exists_le_maximal (Ideal.span {(3 : ℤ)})
    (mt Ideal.span_singleton_eq_top.mp three)
  letI : p.IsMaximal := hp
  let L := Localization.AtPrime p
  have units (s : p.primeCompl) : IsUnit (Int.castRingHom K s.val) := by
    apply isUnit_iff_ne_zero.mpr
    exact Int.cast_ne_zero.mpr fun e => s.property (e ▸ p.zero_mem)
  let g : L →+* K := IsLocalization.lift units
  obtain ⟨V,hV,hl⟩ := IsLocalRing.exists_factor_valuationRing g
  refine ⟨V,(CharP.charP_iff_prime_eq_zero Nat.prime_three).mpr ?_⟩
  rw [Nat.cast_ofNat]
  by_contra hn
  let γ : L →+* V := g.codRestrict V.toSubring hV
  have hu : IsUnit (γ (algebraMap ℤ L 3)) := by
    apply (residue_ne_zero_iff_isUnit _).mp
    rw [map_ofNat, map_ofNat, map_ofNat]
    exact hn
  exact ((IsLocalization.AtPrime.isUnit_to_map_iff L p 3).mp
    (IsUnit.of_map γ _ hu)) (le (Ideal.subset_span (by simp)))

end Sic4.SIC

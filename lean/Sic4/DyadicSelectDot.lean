import Sic4.DyadicDeviation

/-! Restriction of the polarized moment to one residue class. -/
namespace Sic4.Dyadic
open Finset

variable {R F K : Type} [CommRing R] [Field F] [Field K] [CharZero K]

/-- Divide the ambient dot product by four before reducing. The first
deviations vanish on the complementary class. -/
theorem select_dot (φ : R →+* F) (f : R →+* K) (inj : Function.Injective f)
    (s t : Finset (Fin 16)) (dis : Disjoint s t) (all : s ∪ t = univ)
    (A B C : Fin 16 → K) (w y z a b c : Fin 16 → R)
    (ha : ∀ x, A x = f ((if x ∈ t then 1 else 0) + 2 * w x))
    (hb : ∀ x, B x = f ((if x ∈ t then 1 else 0) + 2 * y x))
    (hc : ∀ x, C x = f ((if x ∈ t then 1 else 0) + 2 * z x))
    (sa : ∀ x ∈ s, φ (w x) = 0) (sb : ∀ x ∈ s, φ (y x) = 0)
    (sc : ∀ x ∈ s, φ (z x) = 0) (ta : ∀ x ∈ t, φ (w x) = φ (a x))
    (tb : ∀ x ∈ t, φ (y x) = φ (b x)) (tc : ∀ x ∈ t, φ (z x) = φ (c x))
    (h : ∃ r : R, φ r = 0 ∧ (∑ x, (A x - B x) * (B x - C x)) = 4 * f r) :
    (∑ i ∈ t, (φ (a i) - φ (b i)) * (φ (b i) - φ (c i))) = 0 := by
  obtain ⟨r, hr, prod⟩ := h
  let d (x : Fin 16) := (w x - y x) * (y x - z x)
  have reduced : (∑ x, d x) = r := by
    apply inj
    apply mul_left_cancel₀ (show (4 : K) ≠ 0 by norm_num)
    rw [← prod, map_sum, mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [ha, hb, hc]
    simp only [d, map_mul, map_sub, map_add, map_ofNat]
    ring
  have zero : (∑ x ∈ s, φ (d x)) = 0 := by
    refine sum_eq_zero fun x hx => ?_
    simp only [d, map_mul, map_sub, sa x hx, sb x hx, sc x hx, sub_self, zero_mul]
  have total : (∑ x ∈ t, φ (d x)) = 0 := by
    have e := congrArg φ reduced
    rwa [map_sum, ← all, sum_union dis, zero, zero_add, hr] at e
  rw [← total]
  refine sum_congr rfl fun x hx => ?_
  simp only [d, map_mul, map_sub, ta x hx, tb x hx, tc x hx]

end Sic4.Dyadic

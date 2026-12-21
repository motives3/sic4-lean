import Sic4.LinkScore

/-! Algebraic link weights under an embedding that negates the square root of five. -/
namespace Sic4.Link
open Finset

noncomputable def polyX (G : Label → Label → ℂ) (a b k : Label) : ℂ :=
  5 * (Real.sqrt 5 : ℂ) * (G a b * G b k * G k a + G a k * G k b * G b a) / 2

noncomputable def polyWeight (G : Label → Label → ℂ) (a b : Label) : ℂ :=
  7 * (Real.sqrt 5 : ℂ) - 12 - ∑ k ∈ away a b, (polyX G a b k)^3

theorem polyX_eq (S : SIC) (a b k : Label) :
    polyX (Flow.g S) a b k = (x S a b k : ℂ) := by
  rw [polyX, mul_add]
  change (phase S a b k + phase S a k b) / 2 = _
  rw [← phase_reverse S a b k, Complex.star_def, Complex.add_conj, x]
  push_cast
  ring

theorem polyWeight_eq (S : SIC) (a b : Label) :
    polyWeight (Flow.g S) a b = (weight S a b : ℂ) := by
  simp only [polyWeight, polyX_eq, weight, cubic]
  push_cast
  rfl

theorem twist_x (σ : ℂ →+* ℂ) (neg : σ (Real.sqrt 5 : ℂ) = -(Real.sqrt 5 : ℂ))
    (G : Label → Label → ℂ) (a b k : Label) :
    polyX (fun i j => σ (G i j)) a b k = -σ (polyX G a b k) := by
  simp only [polyX, map_div₀, map_mul, map_add, map_ofNat, neg]
  ring

theorem twist_weight (σ : ℂ →+* ℂ) (neg : σ (Real.sqrt 5 : ℂ) = -(Real.sqrt 5 : ℂ))
    (a b : Label) (ab : a ≠ b) :
    polyWeight (fun i j => σ (Flow.g standard i j)) a b =
      if (Walsh.decode a).1 = (Walsh.decode b).1 then 3 * (Real.sqrt 5 : ℂ) - 18
      else -24 := by
  have sm : (∑ k ∈ away a b, (polyX (fun i j => σ (Flow.g standard i j)) a b k)^3) =
      -σ (cubic standard a b : ℂ) := by
    rw [cubic]
    push_cast
    rw [map_sum, ← sum_neg_distrib]
    apply sum_congr rfl
    intro k _
    rw [twist_x σ neg (Flow.g standard), polyX_eq, map_pow]
    ring
  rw [polyWeight, sm, cubic_standard a b ab]
  split <;> push_cast <;> simp only [map_sub,map_mul,map_ofNat,neg] <;> ring

end Sic4.Link

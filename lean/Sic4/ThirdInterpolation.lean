import Sic4.Basic
import Mathlib.Algebra.Star.BigOperators

/-! A five-node interpolation identity. No division by a node difference occurs. -/

noncomputable section
namespace Sic4
open Finset

def differences (t : Finset Label) (u : Label → ℂ) (i : Label) : ℂ :=
  ∏ j ∈ t.erase i, (u i - u j)

private theorem fourth_terms (t : Finset Label) (u : Label → ℂ)
    (ht : t.card = 5) (i : Label) (hi : i ∈ t) :
    ∃ c d : ℂ, ∀ X : ℂ, (∏ j ∈ t.erase i, (X - u j)) =
      c + d * X + X^4 - ((∑ j ∈ t, u j) - u i) * X^3 +
        (((∑ j ∈ t, u j) - u i)^2 - ((∑ j ∈ t, u j^2) - u i^2))/2 * X^2 := by
  have hc : (t.erase i).card = 4 := by rw [card_erase_of_mem hi, ht]
  obtain ⟨b,c,d,e,hbc,hbd,hbe,hcd,hce,hde,h⟩ := card_eq_four.mp hc
  refine ⟨u b*u c*u d*u e, -(u b*u c*u d+u b*u c*u e+u b*u d*u e+u c*u d*u e), ?_⟩
  intro X
  rw [← sum_erase_add _ u hi, ← sum_erase_add _ (fun j => u j ^ 2) hi, h]
  simp [hbc,hbd,hbe,hcd,hce,hde]
  ring

theorem interpolate_five (t : Finset Label) (u m : Label → ℂ) (ht : t.card = 5)
    (h0 : (∑ i ∈ t, m i) = 0)
    (h1 : (∑ i ∈ t, m i * u i) = 0)
    (h2 : (∑ i ∈ t, m i * u i ^ 2) = 0) :
    ∃ c d : ℂ, ∀ i ∈ t, m i * differences t u i = c + d * u i := by
  have ex (i : Label) : ∃ c d : ℂ, ∀ X : ℂ, i ∈ t →
      m i * (∏ j ∈ t.erase i, (X - u j)) =
      c + d * X + m i * (X^4 - (∑ j ∈ t, u j) * X^3 +
        ((∑ j ∈ t, u j)^2 - (∑ j ∈ t, u j^2))/2 * X^2) +
      (m i * u i) * (X^3 - (∑ j ∈ t, u j)*X^2) + (m i * u i^2) * X^2 := by
    by_cases hi : i ∈ t
    · obtain ⟨c,d,h⟩ := fourth_terms t u ht i hi
      refine ⟨m i*c, m i*d, ?_⟩
      intro X _
      rw [h]
      ring
    · exact ⟨0,0,fun _ h => (hi h).elim⟩
  choose c d eq using ex
  refine ⟨∑ j ∈ t, c j, ∑ j ∈ t, d j, ?_⟩
  intro i hi
  calc
    _ = ∑ j ∈ t, m j * ∏ k ∈ t.erase j, (u i - u k) := by
      rw [sum_eq_single_of_mem i hi]
      · rfl
      · intro j _ hj
        rw [prod_eq_zero (mem_erase.mpr ⟨hj.symm,hi⟩) (sub_self _), mul_zero]
    _ = _ := by
      rw [sum_congr rfl (fun j hj => eq j (u i) hj)]
      simp only [sum_add_distrib, ← sum_mul, h0,h1,h2,zero_mul,add_zero]

theorem mixed_zero (t : Finset Label) (u m b : Label → ℂ) (ht : t.card = 5)
    (h0 : (∑ i ∈ t, m i) = 0)
    (h1 : (∑ i ∈ t, m i * u i) = 0)
    (h2 : (∑ i ∈ t, m i * u i ^ 2) = 0)
    (b0 : (∑ i ∈ t, b i) = 0)
    (b1 : (∑ i ∈ t, b i * u i) = 0)
    (b2 : (∑ i ∈ t, b i * star (u i)) = 0)
    (b3 : (∑ i ∈ t, b i * (u i * star (u i))) = 0) :
    (∑ i ∈ t, b i * (m i * star (m i)) *
      (differences t u i * star (differences t u i))) = 0 := by
  obtain ⟨c,d,h⟩ := interpolate_five t u m ht h0 h1 h2
  have expand (i : Label) (hi : i ∈ t) :
      b i * (m i * star (m i)) * (differences t u i * star (differences t u i)) =
        b i * (c*star c) + b i * u i * (d*star c) +
        b i * star (u i) * (c*star d) + b i * (u i * star (u i)) * (d*star d) := by
    calc
      _ = b i * (m i * differences t u i) * star (m i * differences t u i) := by
        rw [star_mul]; ring
      _ = _ := by rw [h i hi, star_add, star_mul]; ring
  rw [sum_congr rfl expand]
  simp only [sum_add_distrib, ← sum_mul, b0,b1,b2,b3,zero_mul,add_zero]

end Sic4

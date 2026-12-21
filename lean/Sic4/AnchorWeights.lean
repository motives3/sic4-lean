import Sic4.LinkScore

/-! Express the link weight using two oppositely oriented cubic triangles.
The auxiliary vertex ranges over all labels, including both endpoints. -/
noncomputable section
namespace Sic4.Anchor
open Finset Sic4.Link

/-- A charge-zero diagram with two anchors and one free vertex. -/
def phi (S : SIC) (a b : Label) : ℂ := ∑ k, phase S a b k ^ 3

private theorem cube_pair (z : ℂ) (hz : Complex.normSq z = 1) :
    z ^ 3 + (star z) ^ 3 = ((8 * z.re ^ 3 - 6 * z.re : ℝ) : ℂ) := by
  have prod : z * star z = 1 := by
    rw [Complex.star_def, Complex.mul_conj, hz, Complex.ofReal_one]
  have h := Complex.add_conj z
  push_cast at h ⊢
  rw [← Complex.star_def] at h
  calc
    _ = (z + star z) ^ 3 - 3 * (z + star z) := by
      linear_combination -3 * (z + star z) * prod
    _ = _ := by rw [h]; ring

private theorem endpoint (S : SIC) (a b : Label) (ab : a ≠ b) :
    phase S a b b = (Real.sqrt 5 : ℂ) := by
  rw [phase, Flow.diag, mul_one, Flow.digon, if_neg ab]
  ring

/-- The two endpoint labels contribute four copies of the cube of √5. -/
theorem phi_add_swap (S : SIC) (a b : Label) (ab : a ≠ b) :
    phi S a b + phi S b a = 8 * (cubic S a b : ℂ) + 8 * (Real.sqrt 5 : ℂ) := by
  let f (k : Label) := phase S a b k ^ 3 + phase S b a k ^ 3
  have hb : b ∈ univ.erase a := by simp [ab.symm]
  have whole : (∑ k ∈ away a b, f k) + f b + f a = ∑ k, f k := by
    rw [away, sum_erase_add _ f hb, sum_erase_add _ f (mem_univ a)]
  have term (k : Label) (hk : k ∈ away a b) :
      f k = ((8 * x S a b k ^ 3 - 6 * x S a b k : ℝ) : ℂ) := by
    obtain ⟨bk, ak⟩ : k ≠ b ∧ k ≠ a := by simpa [away] using hk
    unfold f
    rw [phase_cyclic S b a k, ← phase_reverse S a b k]
    exact cube_pair _ (phase_normSq S a b k ab ak.symm bk.symm)
  have body : (∑ k ∈ away a b, f k) = ((8 * cubic S a b - 12 * Real.sqrt 5 : ℝ) : ℂ) := by
    rw [sum_congr rfl term, ← Complex.ofReal_sum, sum_sub_distrib, ← mul_sum, ← mul_sum,
      sum_x S a b ab, cubic]
    push_cast
    ring
  have sq5 : (Real.sqrt 5 : ℂ) ^ 2 = 5 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
  rw [phi, phi, ← sum_add_distrib, ← whole, body]
  unfold f
  rw [phase_cyclic S b a b, phase_cyclic S a b a, endpoint S a b ab, endpoint S b a ab.symm]
  push_cast
  linear_combination 4 * (Real.sqrt 5 : ℂ) * sq5

theorem weight_eq (S : SIC) (a b : Label) (ab : a ≠ b) :
    (weight S a b : ℂ) = 8 * (Real.sqrt 5 : ℂ) - 12 - (phi S a b + phi S b a) / 8 := by
  rw [weight, phi_add_swap S a b ab]
  push_cast
  ring

/-- Equality of the global off-diagonal sums already ensures a live edge. -/
theorem supported_of_sum (S : SIC)
    (h : (∑ a, ∑ b ∈ univ.erase a, weight S a b) =
      ∑ a, ∑ b ∈ univ.erase a, weight standard a b) : supported (weight S) := by
  by_contra absent
  have vanish : (∑ a, ∑ b ∈ univ.erase a, weight S a b) = 0 := by
    refine sum_eq_zero fun a _ => sum_eq_zero fun b hb => ?_
    by_contra live
    exact absent ⟨a, b, (mem_erase.mp hb).1.symm, live⟩
  have pos : 0 < total := by
    have q : 2 < Real.sqrt 5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    exact mul_pos (by norm_num) (sub_pos.mpr q)
  rw [vanish] at h
  exact (sum_pos (fun a _ => (standard_sum a).symm ▸ pos) univ_nonempty).ne h

end Sic4.Anchor

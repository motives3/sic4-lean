import Sic4.StarPeak
import Sic4.StarWeight

/-! Two polynomial identities on the fifteen edges through one mark. -/
noncomputable section
namespace Sic4.Link
open Finset

def mass : ℝ := 3 * (Real.sqrt 5 - 2)

def slope : ℝ := g^3 - g^2

def binary (S : SIC) (a : Label) : Prop :=
  ∀ b, a ≠ b → weight S a b * (weight S a b - mass) = 0

def action (S : SIC) (a b : Label) : ℝ :=
  ∑ k ∈ away a b, peak (x S a b k) * weight S a k

def balance (S : SIC) (a : Label) : Prop :=
  ∀ b, a ≠ b → action S a b =
    (2 * peak 1 - slope) * weight S a b + slope * mass

theorem mass_pos : 0 < mass := by
  have t : 2 < Real.sqrt 5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  unfold mass
  linarith

theorem slope_ne : slope ≠ 0 := by
  rw [slope,show g^3 - g^2 = g^2*(g-1) by ring]
  exact mul_ne_zero (pow_ne_zero _ g_pos.ne') (sub_ne_zero.mpr g_lt_one.ne)

variable {S : SIC} {a b : Label}

theorem peak_row (S : SIC) (a b : Label) (ab : a ≠ b) :
    ∑ k ∈ away a b, peak (x S a b k) = 8 * Real.sqrt 5 - 17 - weight S a b := by
  simp only [peak,sum_sub_distrib,← mul_sum, sum_x S a b ab,weight,cubic,g]
  linear_combination -(Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5))

private theorem interchange (s : Finset Label) (f : Label → Label → ℝ) :
    (∑ i ∈ s, ∑ j ∈ s.erase i, f i j) = ∑ i ∈ s, ∑ j ∈ s.erase i, f j i := by
  simp only [← filter_ne',sum_filter]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => if_congr ne_comm rfl rfl

theorem action_sum (S : SIC) (a : Label) :
    (∑ b ∈ univ.erase a, action S a b) =
      (8 * Real.sqrt 5 - 17) * (∑ b ∈ univ.erase a, weight S a b) -
        ∑ b ∈ univ.erase a, (weight S a b)^2 := by
  unfold action away
  rw [interchange (univ.erase a) (fun i j => peak (x S a i j) * weight S a j),
    mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun i hi => ?_
  simp_rw [x_swap S a _ i]
  rw [← sum_mul,← away,peak_row S a i (mem_erase.mp hi).1.symm]
  ring

/-- Summing the fifteen balances determines the second moment from the first. -/
theorem balance.variance (h : balance S a) :
    (∑ b ∈ univ.erase a, (weight S a b)^2) =
      mass * (∑ b ∈ univ.erase a, weight S a b) +
        5 * slope * ((∑ b ∈ univ.erase a, weight S a b) - total) := by
  have id := action_sum S a
  rw [sum_congr rfl (fun b hb => h b (mem_erase.mp hb).1.symm)] at id
  simp only [sum_add_distrib,← mul_sum,sum_const,card_erase_of_mem (mem_univ a),card_univ,
    Fintype.card_fin,nsmul_eq_mul] at id
  rw [show (((16 : ℕ) - 1 : ℕ) : ℝ) = 15 by norm_num] at id
  have eq : 8 * Real.sqrt 5 - 17 = 2 * peak 1 - slope + mass + 5 * slope := by
    rw [peak_top]
    unfold g slope mass
    unfold g
    linear_combination (-Real.sqrt 5 / 2 + 5 / 2) * Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
  rw [eq] at id
  rw [show total = 3 * mass by unfold total mass; ring]
  linear_combination id

theorem binary.weight_eq (p : binary S a) (ab : a ≠ b) (live : weight S a b ≠ 0) :
    weight S a b = mass :=
  sub_eq_zero.mp ((mul_eq_zero.mp (p b ab)).resolve_left live)

theorem balance.row (h : balance S a) (p : binary S a) :
    (∑ b ∈ univ.erase a, weight S a b) = total := by
  have t : (∑ b ∈ univ.erase a, (weight S a b)^2) =
      mass * ∑ b ∈ univ.erase a, weight S a b := by
    rw [mul_sum]
    exact sum_congr rfl fun b hb => by
      linear_combination p b (mem_erase.mp hb).1.symm
  have e := h.variance
  rw [t] at e
  have z : 5 * slope * ((∑ b ∈ univ.erase a, weight S a b) - total) = 0 := by linarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_left (mul_ne_zero (by norm_num) slope_ne))

end Sic4.Link

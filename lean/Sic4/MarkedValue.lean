import Sic4.Marked

/-! Exact evaluation of the marked moment of the Walsh array. The order-three
stabilizer leaves five moving rows to evaluate. We work with unnormalized
real parts until the last step. -/

noncomputable section
namespace Sic4.Walsh
open Finset Complex

private theorem sum15 (f : Label → ℝ) :
    (∑ i ∈ univ.erase (0 : Label), f i) =
      f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 +
      f 9 + f 10 + f 11 + f 12 + f 13 + f 14 + f 15 := by
  have h := sum_erase_add univ f (mem_univ 0)
  rw [eq_sub_iff_add_eq.mpr h]
  simp [Label, Fin.sum_univ_succ]
  ring

private def ix : Label → Index :=
  ![(0,0,0), (0,0,1), (0,1,0), (0,1,1), (1,0,0), (1,0,1), (1,1,0), (1,1,1),
    (2,0,0), (2,0,1), (2,1,0), (2,1,1), (3,0,0), (3,0,1), (3,1,0), (3,1,1)]

private theorem decode_explicit (i : Label) : decode i = ix i := by
  fin_cases i <;> rfl

private def edge (x : ℝ) (i j : Label) : ℂ :=
  overlap (raw x (ix i)) (raw x (ix j))

private def score (x : ℝ) (i j : Label) : ℝ :=
  (edge x 0 i * edge x i j * edge x j 0).re ^ 3

private def row (x : ℝ) (i : Label) : ℝ :=
  (∑ j ∈ univ.erase (0 : Label), score x i j) - score x i i

set_option maxHeartbeats 3000000 in
private theorem row1 (x : ℝ) : row x 1 =
    2*x^18 - 18*x^16 + 72*x^14 - 136*x^12 + 60*x^10 + 228*x^8 -
    472*x^6 + 408*x^4 - 174*x^2 + 30 := by
  rw [row, sum15]
  simp [score, edge, ix, raw, masked, seed, sgn, overlap, dotProduct, Fin.sum_univ_four,
    Complex.star_def]
  ring

set_option maxHeartbeats 8000000 in
private theorem rows (x : ℝ) (i : Fin 4) : row x (![4,5,6,7] i) =
    16*x^12 - 96*x^10 + 528*x^8 - 320*x^6 + 1968*x^4 - 96*x^2 + 48 := by
  rw [row, sum15]
  fin_cases i <;>
    simp [score, edge, ix, raw, masked, seed, sgn, overlap, dotProduct, Fin.sum_univ_four,
      Complex.star_def] <;> ring

private theorem certificate (x : ℝ) (hx : (x^2-2)^2 = 5) :
    3 * (row x 1 + row x 4 + row x 5 + row x 6 + row x 7) = 457728*x^2 + 110592 := by
  have h0 := rows x 0
  have h1 := rows x 1
  have h2 := rows x 2
  have h3 := rows x 3
  simp at h0 h1 h2 h3
  rw [row1, h0, h1, h2, h3]
  linear_combination
    (6*x^14 - 30*x^12 + 102*x^10 + 162*x^8 - 222*x^6 + 6294*x^4 + 19698*x^2 + 109926) * hx

private def factor : ℝ := (5 * Real.sqrt 5) * (normalizer^2)^3

private theorem scale_score (i j : Label) :
    (standard.markedPhase 0 i j).re ^ 3 = factor ^ 3 * score amplitude i j := by
  have gram (k l : Label) : overlap (standard.v k) (standard.v l) =
      ((normalizer ^ 2 : ℝ) : ℂ) * edge amplitude k l := by
    change overlap ((normalizer : ℂ) • raw amplitude (decode k))
      ((normalizer : ℂ) • raw amplitude (decode l)) = _
    rw [scale_overlap, decode_explicit, decode_explicit]
    rfl
  have eq : standard.markedPhase 0 i j =
      (factor : ℂ) * (edge amplitude 0 i * edge amplitude i j * edge amplitude j 0) := by
    rw [SIC.markedPhase, SIC.triple, gram, gram, gram, factor]
    push_cast
    ring
  rw [eq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, mul_pow,
    score]

private def cubed (i : Label) : ℝ :=
  ∑ j ∈ (univ.erase (0 : Label)).erase i, (standard.markedPhase 0 i j).re ^ 3

private theorem cubed_row (i : Label) (hi : i ≠ 0) :
    cubed i = factor ^ 3 * row amplitude i := by
  unfold cubed row
  have h := sum_erase_add (univ.erase (0 : Label)) (score amplitude i)
    (show i ∈ univ.erase (0 : Label) by simp [hi])
  simp only [scale_score, ← mul_sum, eq_sub_iff_add_eq.mpr h]

private theorem rotated (i : Label) : cubed (cycle i) = cubed i := by
  have e : standard.EquivalentVia standard cycle := cycle_mem
  have he := (standard.equivalentVia_iff_triple standard cycle 0).mp e
  have fixed : cycle 0 = 0 := rfl
  rw [fixed] at he
  symm
  unfold cubed
  refine sum_equiv cycle ?_ fun j _ => ?_
  · intro j
    simp only [mem_erase, mem_univ, and_true, cycle.injective.ne_iff]
    rw [← fixed, cycle.injective.ne_iff, fixed]
  · rw [SIC.markedPhase, SIC.markedPhase, he]

private theorem total_cubed : (∑ i ∈ univ.erase (0 : Label), cubed i) =
    factor ^ 3 * (457728 * amplitude ^ 2 + 110592) := by
  have orbit (i : Label) : cubed (cycle (cycle i)) = cubed i :=
    (rotated _).trans (rotated i)
  have he : (∑ i ∈ univ.erase (0 : Label), cubed i) =
      3 * (cubed 1 + cubed 4 + cubed 5 + cubed 6 + cubed 7) := by
    rw [sum15]
    have a1 : cubed 2 = cubed 1 := rotated 1
    have a2 : cubed 3 = cubed 1 := orbit 1
    have b1 : cubed 10 = cubed 4 := rotated 4
    have b2 : cubed 12 = cubed 4 := orbit 4
    have c1 : cubed 8 = cubed 5 := rotated 5
    have c2 : cubed 15 = cubed 5 := orbit 5
    have d1 : cubed 9 = cubed 6 := rotated 6
    have d2 : cubed 13 = cubed 6 := orbit 6
    have e1 : cubed 11 = cubed 7 := rotated 7
    have e2 : cubed 14 = cubed 7 := orbit 7
    rw [a1, a2, b1, b2, c1, c2, d1, d2, e1, e2]
    ring
  rw [he, ← certificate amplitude amplitude_poly, cubed_row 1 (by decide),
    cubed_row 4 (by decide), cubed_row 5 (by decide), cubed_row 6 (by decide),
    cubed_row 7 (by decide)]
  ring

private theorem radical (q : ℝ) (hq : q^2 = 5) :
    4 * (5*q)^3 * (457728 * (2+q) + 110592) = (-648+384*q) * ((2+q)+3)^9 := by
  linear_combination
    (-384*q^8 - 16632*q^7 - 318360*q^6 - 3531960*q^5 - 25027800*q^4 -
      117829800*q^3 - 145125000*q^2 - 305625000*q - 253125000) * hq

private theorem standard_cubic_sum : 4 * (∑ i ∈ univ.erase (0 : Label), cubed i) =
    -648 + 384 * Real.sqrt 5 := by
  rw [total_cubed, factor, amplitude_eq]
  have en := normalizer_eq
  rw [amplitude_eq] at en
  calc
    _ = 4 * (5 * Real.sqrt 5)^3 * (457728 * (2 + Real.sqrt 5) + 110592) *
        (normalizer^2)^9 := by ring
    _ = _ := by
      rw [radical _ (Real.sq_sqrt (by norm_num)), mul_assoc, ← mul_pow, mul_comm _ (normalizer ^ 2),
        en, one_pow, mul_one]

end Sic4.Walsh

namespace Sic4
open Finset Walsh

theorem standard_J : standard.J 0 = -648 + 294 * Real.sqrt 5 := by
  have h : (univ.erase (0 : Label)).card = 15 := by
    rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
  rw [standard.J_cubic]
  simp only [sum_sub_distrib, ← mul_sum]
  have rows : (∑ i ∈ univ.erase (0 : Label), ∑ j ∈ (univ.erase (0 : Label)).erase i,
      (standard.markedPhase 0 i j).re) = 15 * (2 * Real.sqrt 5) := by
    rw [sum_congr rfl (fun i hi => standard.marked_row 0 i (mem_erase.mp hi).1),
      sum_const, h, nsmul_eq_mul, Nat.cast_ofNat]
  rw [rows]
  change 4 * (∑ i ∈ univ.erase (0 : Label), cubed i) - 3 * (15 * (2 * Real.sqrt 5)) = _
  rw [standard_cubic_sum]
  ring

theorem SIC.IsStandard.J_value {S : SIC} (h : S.IsStandard) (a : Label) :
    S.J a = -648 + 294 * Real.sqrt 5 := by rw [h.J_eq, standard_J]

end Sic4

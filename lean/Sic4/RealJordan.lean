import Sic4.Triple
import Mathlib.Algebra.Field.Subfield.Basic

/-! Jordan descent of four-cycle traces. The coordinate formula for
the anticommutator works for arbitrary labels, including coincidences. -/

noncomputable section
namespace Sic4.SIC
open Matrix
open scoped Matrix

variable (S : SIC) (F : Subfield ℝ) (hf : ∀ i j k, (S.triple i j k).re ∈ F)

private theorem add_adj (z : ℂ) : z + star z = ↑(2*z.re) := by
  apply Complex.ext <;> simp [Complex.star_def]
  ring

private theorem anti_trace (i j k : Label) :
    ((S.P i * S.P j + S.P j * S.P i) * S.P k).trace = ↑(2 * (S.triple i j k).re) := by
  rw [← add_adj, S.triple_trace, ← trace_conjTranspose, conjTranspose_mul, conjTranspose_mul,
    S.P_hermitian, S.P_hermitian, S.P_hermitian, trace_mul_comm (S.P k), Matrix.add_mul,
    trace_add]

private theorem anti_trace_pair (i j : Label) :
    (S.P i * S.P j + S.P j * S.P i).trace = ↑(2 * (S.P i * S.P j).trace.re) := by
  rw [← add_adj, ← trace_conjTranspose, conjTranspose_mul, S.P_hermitian, S.P_hermitian,
    trace_add]

private theorem pair_in_field (i j : Label) : (S.P i * S.P j).trace.re ∈ F := by
  rw [S.tr_pair]
  split
  · rw [Complex.one_re]
    exact F.one_mem
  · have eq : ((1/5:ℂ).re) = 1/5 := by norm_num
    rw [eq]
    exact F.div_mem F.one_mem (ofNat_mem F 5)

include hf in
theorem jordan_coordinates (i j : Label) :
    ∃ c : Label → ℝ, (∀ x, c x ∈ F) ∧
      ∑ x, (c x : ℂ) • S.P x = S.P i * S.P j + S.P j * S.P i := by
  refine ⟨fun x => (5 * (2 * (S.triple i j x).re) - 2 * (S.P i * S.P j).trace.re) / 4,
    fun x => F.div_mem (F.sub_mem
      (F.mul_mem (ofNat_mem F 5) (F.mul_mem (ofNat_mem F 2) (hf i j x)))
      (F.mul_mem (ofNat_mem F 2) (S.pair_in_field F i j))) (ofNat_mem F 4), ?_⟩
  have hc := S.coordinates (S.P i * S.P j + S.P j * S.P i)
  simpa only [S.anti_trace, S.anti_trace_pair, Complex.ofReal_mul, Complex.ofReal_sub,
    Complex.ofReal_div, Complex.ofReal_ofNat] using hc

private def cycle (i j k l : Label) : ℝ := (S.P i * S.P j * S.P k * S.P l).trace.re

include hf in
private theorem jordan_pair (i j k l : Label) :
    S.cycle i j k l + S.cycle j i k l ∈ F := by
  obtain ⟨c,hc,he⟩ := S.jordan_coordinates F hf i j
  have eq : S.cycle i j k l + S.cycle j i k l = ∑ x, c x * (S.triple x k l).re := by
    unfold cycle
    rw [← Complex.add_re, ← trace_add, ← Matrix.add_mul, ← Matrix.add_mul, ← he]
    simp only [Finset.sum_mul, smul_mul_assoc, trace_sum, trace_smul, smul_eq_mul,
      ← Complex.coe_reAddGroupHom, map_sum, S.triple_trace]
    apply Finset.sum_congr rfl
    intro x _
    rw [Complex.coe_reAddGroupHom, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
  rw [eq]
  exact F.sum_mem fun x _ => F.mul_mem (hc x) (hf x k l)

private theorem cycle_rotate (i j k l : Label) : S.cycle i j k l = S.cycle j k l i := by
  unfold cycle
  rw [Matrix.mul_assoc (S.P i) (S.P j) (S.P k),
    Matrix.mul_assoc (S.P i) (S.P j * S.P k) (S.P l), trace_mul_comm (S.P i)]

private theorem cycle_reverse (i j k l : Label) : S.cycle i j k l = S.cycle l k j i := by
  unfold cycle
  conv => lhs; rw [← Complex.conj_re, ← Complex.star_def, ← trace_conjTranspose]
  simp only [conjTranspose_mul, S.P_hermitian, Matrix.mul_assoc]

include hf in
theorem real_four_cycle (i j k l : Label) :
    (S.P i * S.P j * S.P k * S.P l).trace.re ∈ F := by
  have hxy := S.jordan_pair F hf i j k l
  have hxz := S.jordan_pair F hf j k l i
  have hzy := S.jordan_pair F hf i k j l
  rw [← S.cycle_rotate i j k l, ← S.cycle_rotate i k j l] at hxz
  rw [S.cycle_rotate k i j l, S.cycle_reverse i j l k,
    S.cycle_rotate k l j i, S.cycle_rotate l j i k] at hzy
  have h := F.div_mem (F.sub_mem (F.add_mem hxy hxz) hzy) (ofNat_mem F 2)
  change S.cycle i j k l ∈ F
  convert h using 1
  ring

theorem shared_trace_product (a i j k : Label) :
    S.triple a i j * star (S.triple a i k) =
      (S.P i * S.P a).trace * (S.P i * S.P j * S.P a * S.P k).trace := by
  have t : S.triple a i j = (S.P i * S.P j * S.P a).trace := by
    rw [S.triple_trace, Matrix.mul_assoc, trace_mul_comm (S.P a)]
  have t' : star (S.triple a i k) = (S.P k * S.P i * S.P a).trace := by
    rw [S.triple_trace, ← trace_conjTranspose, conjTranspose_mul, conjTranspose_mul,
      S.P_hermitian, S.P_hermitian, S.P_hermitian, Matrix.mul_assoc]
  rw [t, t', S.product_entry]
  let X := S.P j * S.P a * S.P k
  have e : S.P i * S.P j * S.P a * (S.P k * S.P i) * S.P a =
      S.P i * (X * (S.P i * S.P a)) := by
    unfold X
    simp only [Matrix.mul_assoc]
  rw [e, trace_mul_comm (S.P i), Matrix.mul_assoc X, S.sandwich, mul_smul_comm,
    trace_smul, smul_eq_mul, trace_mul_comm X]
  simp only [X, Matrix.mul_assoc]

include hf in
theorem shared_imag (a i j k : Label) :
    (S.triple a i j).im * (S.triple a i k).im ∈ F := by
  have h := congrArg Complex.re (S.shared_trace_product a i j k)
  rw [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im,
    Complex.mul_re] at h
  have him : (S.P i * S.P a).trace.im = 0 := by
    rw [S.tr_pair]
    split <;> norm_num
  rw [him, zero_mul, sub_zero, mul_neg, sub_neg_eq_add] at h
  rw [show (S.triple a i j).im * (S.triple a i k).im =
    (S.P i * S.P a).trace.re * (S.P i * S.P j * S.P a * S.P k).trace.re -
      (S.triple a i j).re * (S.triple a i k).re from by rw [← h, add_sub_cancel_left]]
  exact F.sub_mem (F.mul_mem (S.pair_in_field F i a) (S.real_four_cycle F hf i j a k))
    (F.mul_mem (hf a i j) (hf a i k))

end Sic4.SIC

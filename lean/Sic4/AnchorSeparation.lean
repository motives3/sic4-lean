import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Separation for the three-anchor Gram test

Put the compressed matrices on the diagonal of one matrix indexed by `ι`.
The rounded and error tensors have a parameter index `κ` in the last slot.
The three scalar certificate inequalities in `direction_eq_zero` concern
their coefficients, before any choice of a direction. The proof uses only
finite sums over the reals.
-/

namespace Sic4.Anchor

open Finset

noncomputable section

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Squared Euclidean norm of a parameter or a trace vector. -/
def sqNorm (v : κ → ℝ) : ℝ := ∑ a, (v a) ^ 2

/-- Squared Frobenius norm. -/
def frobeniusSq (A : ι → ι → ℝ) : ℝ := ∑ i, ∑ j, (A i j) ^ 2

def tr (A : ι → ι → ℝ) : ℝ := ∑ i, A i i

def evaluate (R : ι → ι → κ → ℝ) (v : κ → ℝ) (i j : ι) : ℝ :=
  ∑ a, R i j a * v a

def traceVector (R : ι → ι → κ → ℝ) (a : κ) : ℝ := ∑ i, R i i a

def coeffSq (E : ι → ι → κ → ℝ) : ℝ := ∑ i, ∑ j, sqNorm (E i j)

/-- Gram matrix of the flattened coefficient matrices, minus the identity. -/
def gramError [DecidableEq κ] (R : ι → ι → κ → ℝ) (a b : κ) : ℝ :=
  (∑ i, ∑ j, R i j a * R i j b) - if a = b then 1 else 0

/-- Only the inequalities from the two-by-two principal minors are needed. -/
theorem frobeniusSq_le_trace_sq (A : ι → ι → ℝ)
    (h : ∀ i j, A i j ^ 2 ≤ A i i * A j j) : frobeniusSq A ≤ tr A ^ 2 := by
  simp only [frobeniusSq, tr, pow_two, sum_mul, mul_sum]
  exact sum_le_sum fun i _ => sum_le_sum fun j _ => by
    simpa only [pow_two, mul_comm] using h i j

private theorem trace_sq_le (A : ι → ι → ℝ) (hsize : Fintype.card ι ≤ 676) :
    tr A ^ 2 ≤ 676 * frobeniusSq A := by
  have hc : (Fintype.card ι : ℝ) ≤ 676 := by exact_mod_cast hsize
  have h := sum_mul_sq_le_sq_mul_sq univ (fun _ : ι => (1 : ℝ)) (fun i => A i i)
  simp only [one_mul, one_pow, sum_const, card_univ, nsmul_eq_mul, mul_one] at h
  have hd : (∑ i, A i i ^ 2) ≤ frobeniusSq A :=
    sum_le_sum fun i _ => single_le_sum (f := fun j => A i j ^ 2)
      (fun j _ => sq_nonneg _) (mem_univ i)
  exact h.trans (mul_le_mul hc hd (sum_nonneg fun _ _ => sq_nonneg _) (by norm_num))

private theorem eval_sq_le (E : ι → ι → κ → ℝ) (v : κ → ℝ) :
    frobeniusSq (evaluate E v) ≤ coeffSq E * sqNorm v := by
  simp only [frobeniusSq, coeffSq, sum_mul]
  exact sum_le_sum fun i _ => sum_le_sum fun j _ =>
    sum_mul_sq_le_sq_mul_sq univ (E i j) v

private theorem eval_trace_sq_le (R : ι → ι → κ → ℝ) (v : κ → ℝ) :
    tr (evaluate R v) ^ 2 ≤ sqNorm (traceVector R) * sqNorm v := by
  have ht : tr (evaluate R v) = ∑ a, traceVector R a * v a := by
    simp only [tr, evaluate, traceVector, sum_mul]
    exact sum_comm
  rw [ht]
  exact sum_mul_sq_le_sq_mul_sq univ (traceVector R) v

private theorem swap_pairs (f : ι → ι → κ → κ → ℝ) :
    (∑ i, ∑ j, ∑ a, ∑ b, f i j a b) = ∑ a, ∑ b, ∑ i, ∑ j, f i j a b := by
  simpa only [sum_product] using
    (sum_comm (s := (univ : Finset ι) ×ˢ univ) (t := (univ : Finset κ) ×ˢ univ)
      (f := fun p q => f p.1 p.2 q.1 q.2))

private theorem gram_form [DecidableEq κ] (R : ι → ι → κ → ℝ) (v : κ → ℝ) :
    (∑ a, ∑ b, gramError R a b * (v a * v b)) =
      frobeniusSq (evaluate R v) - sqNorm v := by
  have he : frobeniusSq (evaluate R v) =
      ∑ a, ∑ b, (∑ i, ∑ j, R i j a * R i j b) * (v a * v b) := by
    calc
      _ = ∑ i, ∑ j, ∑ a, ∑ b, R i j a * R i j b * (v a * v b) := by
        simp only [frobeniusSq, evaluate, pow_two, sum_mul, mul_sum]
        refine sum_congr rfl fun i _ => sum_congr rfl fun j _ =>
          sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
        ring
      _ = _ := by
        simp only [sum_mul]
        exact swap_pairs (fun i j a b => R i j a * R i j b * (v a * v b))
  rw [he]
  simp [gramError, sub_mul, sum_sub_distrib, ite_mul, sqNorm, pow_two]

/-- The Gram defect bound yields a uniform lower bound on squared lengths. -/
theorem rounded_lower [DecidableEq κ] (R : ι → ι → κ → ℝ)
    (hG : frobeniusSq (gramError R) ≤ 1 / 16) (v : κ → ℝ) :
    3 / 4 * sqNorm v ≤ frobeniusSq (evaluate R v) := by
  have hv : 0 ≤ sqNorm v := sum_nonneg fun _ _ => sq_nonneg _
  have ht : (∑ a, ∑ b, (v a * v b) ^ 2) = sqNorm v ^ 2 := by
    simp only [sqNorm, pow_two, sum_mul, mul_sum]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    ring
  have h := sum_mul_sq_le_sq_mul_sq ((univ : Finset κ) ×ˢ univ)
    (fun p => gramError R p.1 p.2) (fun p => v p.1 * v p.2)
  simp only [sum_product, gram_form, ht] at h
  have hsq : (sqNorm v - frobeniusSq (evaluate R v)) ^ 2 ≤ (sqNorm v / 4) ^ 2 := by
    rw [sub_sq_comm]
    exact h.trans ((mul_le_mul_of_nonneg_right hG (sq_nonneg (sqNorm v))).trans_eq
      (by ring))
  linarith only [le_of_sq_le_sq hsq (by positivity)]

/-- The exact compressed matrix is the rounded value plus its error. -/
def compressed (R E : ι → ι → κ → ℝ) (v : κ → ℝ) (i j : ι) : ℝ :=
  evaluate R v i j + evaluate E v i j

/-- Any direction with positive semidefinite compressed blocks vanishes.
The bounds on the Gram defect, trace vector and error are all squared.
The error bound here allows a total Frobenius error of one hundredth. -/
theorem direction_eq_zero [DecidableEq κ] (R E : ι → ι → κ → ℝ)
    (hsize : Fintype.card ι ≤ 676)
    (hG : frobeniusSq (gramError R) ≤ 1 / 16)
    (ht : sqNorm (traceVector R) ≤ 1 / 16)
    (he : coeffSq E ≤ 1 / 10000)
    (v : κ → ℝ)
    (hpsd : ∀ i j, compressed R E v i j ^ 2 ≤
      compressed R E v i i * compressed R E v j j) : v = 0 := by
  have hv : 0 ≤ sqNorm v := sum_nonneg fun _ _ => sq_nonneg _
  have he' := (eval_sq_le E v).trans (mul_le_mul_of_nonneg_right he hv)
  have ht' := (eval_trace_sq_le R v).trans (mul_le_mul_of_nonneg_right ht hv)
  have hte := trace_sq_le (evaluate E v) hsize
  have hp := frobeniusSq_le_trace_sq (compressed R E v) hpsd
  have htr : tr (compressed R E v) = tr (evaluate R v) + tr (evaluate E v) := by
    simp only [tr, compressed, sum_add_distrib]
  have hsum : tr (compressed R E v) ^ 2 ≤
      2 * tr (evaluate R v) ^ 2 + 2 * tr (evaluate E v) ^ 2 := by
    rw [htr]
    nlinarith only [sq_nonneg (tr (evaluate R v) - tr (evaluate E v))]
  have hdiff : frobeniusSq (evaluate R v) ≤
      2 * frobeniusSq (compressed R E v) + 2 * frobeniusSq (evaluate E v) := by
    simp only [frobeniusSq, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    unfold compressed
    nlinarith only [sq_nonneg (evaluate R v i j + 2 * evaluate E v i j)]
  have hz : sqNorm v ≤ 0 := by
    linarith only [rounded_lower R hG v, he', ht', hte, hp, hsum, hdiff]
  funext a
  change v a = 0
  have ha : v a ^ 2 ≤ sqNorm v :=
    single_le_sum (f := fun b => v b ^ 2) (fun _ _ => sq_nonneg _) (mem_univ a)
  nlinarith only [ha, hz]

end

end Sic4.Anchor


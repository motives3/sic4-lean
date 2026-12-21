import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-! Counting real values on an edge via the power basis of √g. -/
namespace Sic4.Link

noncomputable section

open Finset

def g : ℝ := (Real.sqrt 5 - 1) / 2

def palette (x : ℝ) : Prop := x = 1 ∨ x = 0 ∨ x = g ∨ x ^ 2 = g

theorem g_sq : g ^ 2 = 1 - g := by
  unfold g
  linear_combination Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5) / 4

theorem g_pos : 0 < g := by
  unfold g
  have : (1 : ℝ) < Real.sqrt 5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  linarith

theorem g_lt_one : g < 1 := by
  unfold g
  have : Real.sqrt 5 < (3 : ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  linarith

private lemma coeff (a b : ℤ) (h : (a : ℝ) + b * g = 0) : a = 0 ∧ b = 0 := by
  by_cases hb : b = 0
  · subst b
    simp at h
    exact ⟨h, rfl⟩
  have hlt : a.natAbs < b.natAbs := by
    have e : (a : ℝ) = -((b : ℝ) * g) := by linarith
    have ht : |(a : ℝ)| < |(b : ℝ)| := by
      rw [e, abs_neg, abs_mul, abs_of_pos g_pos]
      exact mul_lt_of_lt_one_right (abs_pos.mpr (Int.cast_ne_zero.mpr hb)) g_lt_one
    have hi : |a| < |b| := by exact_mod_cast ht
    rw [← Nat.cast_lt (α := ℤ), Int.natCast_natAbs, Int.natCast_natAbs]
    exact hi
  have eq : ((a+b : ℤ) : ℝ) + a*g = 0 := by
    push_cast
    linear_combination (1+g)*h - (b : ℝ)*g_sq
  obtain ⟨h1,h2⟩ := coeff (a+b) a eq
  omega
termination_by b.natAbs

private def code (a b : ℤ) (x : ℝ) : Prop :=
  ∃ c d : ℤ, x = (a : ℝ) + b * g + (c + d * g) * Real.sqrt g

private lemma radical_sq : (Real.sqrt g) ^ 2 = g := Real.sq_sqrt g_pos.le

/-- Squaring and replacing g by its negative algebraic conjugate separates both
coefficients of the quadratic subfield from the radical part. -/
private lemma code_zero {a b : ℤ} (h : code a b 0) : a = 0 ∧ b = 0 := by
  obtain ⟨c,d,h⟩ := h
  have sq : ((a : ℝ) + b*g)^2 = g * (c + d*g)^2 := by
    rw [show (a : ℝ) + b*g = -(c + d*g) * Real.sqrt g by linarith,
      mul_pow, neg_sq, radical_sq, mul_comm]
  let A := a^2 + b^2 - 2*c*d + d^2
  let B := 2*a*b - b^2 - c^2 + 2*c*d - 2*d^2
  have expand (u : ℝ) (hu : u^2 = 1-u) :
      ((a : ℝ) + b*u)^2 - u*(c+d*u)^2 = (A : ℝ) + B*u := by
    unfold A B
    push_cast
    linear_combination ((b : ℝ)^2 - 2*c*d + d^2 - d^2*u) * hu
  obtain ⟨ha,hb⟩ := coeff A B (by rw [← expand g g_sq, sq, sub_self])
  let t := -1-g
  have ht : t^2 = 1-t := by unfold t; linear_combination g_sq
  have eq := expand t ht
  rw [ha,hb] at eq
  have nonpos : t * ((c : ℝ) + d*t)^2 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by unfold t; linarith [g_pos]) (sq_nonneg _)
  have old : (a : ℝ) + b*t = 0 := by
    have : ((a : ℝ) + b*t)^2 = 0 := by
      push_cast at eq
      linarith [sq_nonneg ((a : ℝ) + b*t)]
    exact sq_eq_zero_iff.mp this
  unfold t at old
  obtain ⟨h1,h2⟩ := coeff (a-b) (-b) (by push_cast; linarith)
  omega

private lemma code_unique {a b : ℤ} {x : ℝ} (h : code a b x)
    (u v : ℤ) (hx : x = (u : ℝ) + v*g) : a = u ∧ b = v := by
  obtain ⟨c,d,h⟩ := h
  obtain ⟨e,f⟩ := code_zero (a := a-u) (b := b-v) (by
    refine ⟨c,d,?_⟩
    push_cast
    linarith)
  omega

private lemma code_sum {I : Type} (s : Finset I) (a b : I → ℤ) (x : I → ℝ)
    (h : ∀ i ∈ s, code (a i) (b i) (x i)) :
    code (∑ i ∈ s, a i) (∑ i ∈ s, b i) (∑ i ∈ s, x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0,0,by simp⟩
  | @insert i t hi ih =>
    obtain ⟨c,d,e⟩ := h i (mem_insert_self _ _)
    obtain ⟨C,D,E⟩ := ih (fun j hj => h j (mem_insert_of_mem hj))
    refine ⟨c+C,d+D,?_⟩
    rw [sum_insert hi, sum_insert hi, sum_insert hi, e, E]
    push_cast
    ring

private def hit (x t : ℝ) : ℤ := if x = t then 1 else 0

private lemma entry {x : ℝ} (p : palette x) :
    (∃ k : ℤ, x = (hit x 1 : ℝ) + hit x g * g + k * Real.sqrt g) ∧
    code (hit x 1 + hit x g) (1 - hit x 0 - hit x 1 - 2*hit x g) (x^2) := by
  have n0 : g ≠ 0 := g_pos.ne'
  have n1 : g ≠ 1 := g_lt_one.ne
  rcases p with rfl|rfl|rfl|e
  · exact ⟨⟨0,by norm_num [hit,n1.symm]⟩,⟨0,0,by norm_num [hit,n1.symm]⟩⟩
  · exact ⟨⟨0,by norm_num [hit,n0.symm]⟩,⟨0,0,by norm_num [hit,n0.symm]⟩⟩
  · exact ⟨⟨0,by norm_num [hit,n0,n1]⟩,⟨0,0,by norm_num [hit,n0,n1]; linarith [g_sq]⟩⟩
  · have x0 : x ≠ 0 := by rintro rfl; apply n0; simpa using e.symm
    have x1 : x ≠ 1 := by rintro rfl; apply n1; simpa using e.symm
    have xg : x ≠ g := by
      rintro rfl
      have hh := mul_eq_zero.mp (show g * (g-1) = 0 by linarith)
      exact hh.elim x0 (fun h => x1 (sub_eq_zero.mp h))
    constructor
    · rcases sq_eq_sq_iff_eq_or_eq_neg.mp (e.trans radical_sq.symm) with h|h
      · exact ⟨1,by norm_num [hit,x0,x1,xg]; exact h⟩
      · exact ⟨-1,by norm_num [hit,x0,x1,xg]; exact h⟩
    · exact ⟨0,0,by norm_num [hit,x0,x1,xg,e]⟩

private lemma single {x : ℝ} (p : palette x) : code (hit x 1) (hit x g) x := by
  obtain ⟨k,h⟩ := (entry p).1
  exact ⟨k,0,by simpa using h⟩

private lemma product {x y : ℝ} (p : palette x) (q : palette y) :
    ∃ b : ℤ, code (hit x 1 * hit y 1 + hit x g * hit y g) b (x*y) := by
  obtain ⟨k,h⟩ := (entry p).1
  obtain ⟨l,e⟩ := (entry q).1
  refine ⟨hit x 1 * hit y g + hit x g * hit y 1 - hit x g * hit y g + k*l,
    hit x 1*l + hit y 1*k, hit x g*l + hit y g*k, ?_⟩
  conv_lhs => rw [h,e]
  push_cast
  linear_combination ((hit x g : ℝ) * hit y g) * g_sq + ((k : ℝ) * l) * radical_sq

theorem palette_counts {I : Type} (s : Finset I) (x : I → ℝ)
    (size : s.card = 14) (hx : ∀ i ∈ s, palette (x i))
    (first : ∑ i ∈ s, x i = 2 * Real.sqrt 5)
    (second : ∑ i ∈ s, (x i)^2 = 6) :
    (s.filter fun i => x i = 1).card = 2 ∧ (s.filter fun i => x i = 0).card = 4 := by
  have h := code_sum s (fun i => hit (x i) 1) (fun i => hit (x i) g) x
    (fun i hi => single (hx i hi))
  have k := code_sum s (fun i => hit (x i) 1 + hit (x i) g)
    (fun i => 1 - hit (x i) 0 - hit (x i) 1 - 2 * hit (x i) g)
    (fun i => (x i)^2) (fun i hi => (entry (hx i hi)).2)
  have hc := code_unique h 2 4 (by rw [first]; unfold g; push_cast; ring)
  have kc := code_unique k 6 0 (by rw [second]; norm_num)
  simp only [hit,sum_sub_distrib,sum_add_distrib,← mul_sum,sum_boole,sum_const,
    nsmul_eq_mul,mul_one] at hc kc
  omega

theorem palette_pair {I : Type} (s : Finset I) (x y : I → ℝ)
    (hx : ∀ i ∈ s, palette (x i)) (hy : ∀ i ∈ s, palette (y i))
    (prod : ∑ i ∈ s, x i * y i = 1) :
    ∃ i ∈ s, (x i = 1 ∧ y i = 1) ∨ (x i = g ∧ y i = g) := by
  classical
  let a := fun i => hit (x i) 1 * hit (y i) 1 + hit (x i) g * hit (y i) g
  let b := fun i => if hi : i ∈ s then (product (hx i hi) (hy i hi)).choose else 0
  have h := code_sum s a b (fun i => x i * y i) (by
    intro i hi
    simp only [b,dif_pos hi]
    exact (product (hx i hi) (hy i hi)).choose_spec)
  have tot := (code_unique h 1 0 (by rw [prod]; norm_num)).1
  by_contra hn
  have h0 : ∑ i ∈ s, a i = 0 := by
    refine sum_eq_zero ?_
    intro i hi
    by_cases h1 : x i = 1
    · have h2 : y i ≠ 1 := fun e => hn ⟨i,hi,Or.inl ⟨h1,e⟩⟩
      simp [a,hit,h1,h2,g_lt_one.ne']
    by_cases hg : x i = g
    · have h2 : y i ≠ g := fun e => hn ⟨i,hi,Or.inr ⟨hg,e⟩⟩
      simp [a,hit,hg,h2,g_lt_one.ne]
    simp [a,hit,h1,hg]
  omega

end
end Sic4.Link

import Sic4.AnchorCorrectionInt
import Mathlib.Algebra.BigOperators.Fin

/-! Signed packing of all the rows in a column for the pivot residuals.
The mass travels with the integer and bounds each coefficient before
digits are read. Only a successful bound permits unpacking. -/
namespace Sic4.Anchor.Columns

open Finset
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

def base : ℤ := 2^416
def half : ℤ := 2^415

variable {m n r : ℕ}

def join (f : Fin r → ℤ) := ∑ i, f i * base^i.val

def lane (z : ℤ) (i : Fin r) : ℤ := (z / base^i.val) % base

private theorem join_step (v : Fin (n+1) → ℤ) :
    join v = v 0 + base * join (fun i : Fin n => v i.succ) := by
  unfold join
  rw [Fin.sum_univ_succ, mul_sum]
  simp only [Fin.val_zero,pow_zero,mul_one,Fin.val_succ,pow_succ]
  congr 1
  exact sum_congr rfl fun _ _ => by ring

theorem read_join (v : Fin n → ℤ) (h : ∀ i, 0 ≤ v i ∧ v i < base) (i : Fin n) :
    lane (join v) i = v i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [join_step]
    cases i using Fin.cases with
    | zero =>
      rw [lane,Fin.val_zero,pow_zero,Int.ediv_one,Int.add_mul_emod_self_left]
      exact Int.emod_eq_of_lt (h 0).1 (h 0).2
    | succ i =>
      have hr : 0 < base := by decide +kernel
      rw [lane,Fin.val_succ,pow_succ',← Int.ediv_ediv hr.le, Int.add_mul_ediv_left _ _ hr.ne',
        Int.ediv_eq_zero_of_lt (h 0).1 (h 0).2, zero_add]
      exact ih (fun i => v i.succ) (fun i => h i.succ) i

/-- A direct list sum avoids the irreducible choice of a finite enumeration. -/
def sumZ (f : Fin m → ℤ) : ℤ := (List.ofFn f).sum

theorem sumZ_eq (f : Fin m → ℤ) : sumZ f = ∑ i, f i := List.sum_ofFn

def pack (f : Fin r → ℤ) : ℤ := sumZ fun i => f i <<< (416*i.val)

theorem pack_eq (f : Fin r → ℤ) : pack f = join f := by
  simp only [pack,sumZ_eq,join,Int.shiftLeft_eq,pow_mul,base]

structure Column where
  number : ℤ
  mass : ℤ
  deriving DecidableEq

def make (f : Fin r → ℤ) : Column := ⟨pack f,sumZ (fun i => |f i|)⟩

def Fits (p : Column) (v : Fin r → ℤ) : Prop :=
  p.number = join v ∧ ∀ i, |v i| ≤ p.mass

theorem make_fits (f : Fin r → ℤ) : Fits (make f) f := by
  refine ⟨pack_eq _,fun i => ?_⟩
  rw [make,sumZ_eq]
  exact single_le_sum (f := fun i => |f i|) (fun i _ => abs_nonneg _) (mem_univ i)

def subtract (p q : Column) : Column := ⟨p.number-q.number, p.mass+q.mass⟩

theorem Fits.sub {p q : Column} {v u : Fin r → ℤ} (h : Fits p v) (k : Fits q u) :
    Fits (subtract p q) (fun i => v i - u i) := by
  constructor
  · simp only [subtract,h.1,k.1,join,sub_mul,sum_sub_distrib]
  exact fun i => (abs_sub _ _).trans (add_le_add (h.2 i) (k.2 i))

def combine (p : Fin m → Column) (w : Fin m → ℤ) : Column :=
  ⟨sumZ (fun k => (p k).number * w k), sumZ (fun k => (p k).mass * |w k|)⟩

theorem combine_fits {p : Fin m → Column} (M : Matrix (Fin r) (Fin m) ℤ)
    (h : ∀ j, Fits (p j) (fun i => M i j)) (w : Fin m → ℤ) :
    Fits (combine p w) (fun i => ∑ j, M i j * w j) := by
  constructor
  · have eq (j : Fin m) := (h j).1
    simp only [combine, sumZ_eq, eq, join, sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  intro i
  rw [combine,sumZ_eq,sumZ_eq]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine sum_le_sum fun j _ => ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right ((h j).2 i) (abs_nonneg _)

def read (r : ℕ) (p : Column) (i : Fin r) : ℤ :=
  lane (p.number + pack (fun _ : Fin r => half)) i - half

theorem Fits.read_eq {p : Column} {v : Fin r → ℤ} (h : Fits p v)
    (small : p.mass < half) (i : Fin r) : read r p i = v i := by
  have bound (j : Fin r) : 0 ≤ v j + half ∧ v j + half < base := by
    obtain ⟨a,b⟩ := abs_lt.mp ((h.2 j).trans_lt small)
    have t : base = half + half := by decide +kernel
    omega
  have eq : p.number + pack (fun _ : Fin r => half) = join (fun j => v j + half) := by
    simp only [h.1,pack_eq,join,add_mul,sum_add_distrib]
  rw [read, eq, read_join _ bound,add_sub_cancel_right]

def norm (r : ℕ) (p : Column) : ℤ :=
  if p.mass < half then sumZ (fun i => read r p i ^ 2) else 2^500

theorem Fits.norm_of_le {p : Column} {v : Fin r → ℤ} (h : Fits p v)
    (lim : norm r p < 2^500) : norm r p = ∑ i, v i ^ 2 := by
  have small : p.mass < half := by
    by_contra hn
    rw [norm,if_neg hn] at lim
    exact (lt_irrefl _ lim)
  simp only [norm, if_pos small, sumZ_eq,h.read_eq small]

theorem norm_sound (M : Matrix (Fin r) (Fin m) ℤ)
    (p : Fin m → Column) (h : ∀ j, Fits (p j) (fun i => M i j)) {b : ℤ}
    (hb : b < 2^500) (test : sumZ (fun j => norm r (p j)) ≤ b) :
    Round.kernelGram M ≤ b := by
  have nn (j : Fin m) (_ : j ∈ univ) : 0 ≤ norm r (p j) := by
    rw [norm]
    split
    · rw [sumZ_eq]
      exact sum_nonneg fun _ _ => sq_nonneg _
    · norm_num
  rw [sumZ_eq] at test
  have hj (j : Fin m) := (h j).norm_of_le
    ((single_le_sum nn (mem_univ j)).trans_lt (test.trans_lt hb))
  simp only [hj] at test
  rw [Round.kernelGram,sum_comm]
  exact test

end Sic4.Anchor.Columns

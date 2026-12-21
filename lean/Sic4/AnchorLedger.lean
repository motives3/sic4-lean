import Sic4.AnchorAssembly
import Sic4.AnchorParameters
import Sic4.AnchorQueryRows
import Sic4.AnchorPivotFamily
import Sic4.AnchorRankTables
import Sic4.AnchorErrorsOrder

/-! Separating the remaining discrete obligations from the classification.
All independent variables in the integer comparisons are fixed explicitly.
The choice of elimination record and reduction path is immaterial. -/
namespace Sic4.Anchor.Data

open Elim Round

set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

def top (_b : Fin 12) (_i _j : Fin (size _b)) : ℕ := 32

def fixedInput (b : Fin 12) :=
  scaledRows rationalRows parameter Pivots.shift top b

def fixedOutput (b : Fin 12) :=
  rounded (Pivots.Y b) (fixedInput b)

/-- These closed integer propositions do not quantify over SICs. -/
structure Comparisons : Prop where
  scale : ∀ b, estimate (fixedInput b) ≤ (512 * 2^12)^2
  gram : 16 * gramNumerator fixedOutput ≤ 2^96
  trace : 16 * traceNumerator fixedOutput ≤ 2^48

/-- The arithmetic is tied to the same diagram labels as the Gram proof. -/
structure Reduction where
  dict : ℕ → Stored
  records : ℕ
  steps : ℕ
  start : Fin records → Sparse ℕ
  minors : ∀ l, Minor dict order5 (start l)
  tape : Tape ℕ (Fin records) steps
  valid : tape.valid start
  indices : List (Fin 539 × ℕ)
  raw : ∀ b, Fin (size b) → Fin (size b) → Sparse ℕ
  queries : ∀ b i j, Query dict (query b i j) (raw b i j) (rationalRows b i j).rad
  recipes : ∀ b, Fin (size b) → Fin (size b) → Recipe (Fin records ⊕ Fin steps)
  check : ∀ b i j, checkEntry (tape.allRows start) indices (raw b i j)
    (rationalRows b i j) (recipes b i j) = true

theorem sizes : ∀ b, size b ≤ 242 := by decide +kernel

theorem ranks_checked (b : Fin 12) :
    (Correction.parts (reference b)).rank ≤ Pivots.rank b :=
  Pivots.ranks rank32 rank40 rank41 rank50 b

theorem shift_le (b : Fin 12) (i : Fin (size b)) : Pivots.shift b i ≤ 16 :=
  (Pivots.checked b).2.2.2.2.1 i

abbrev Kernels := ∀ b, Correction.KernelCheck (Fin (Pivots.rank b))
  (reference b) (tables standard b) (diagonalScale Pivots.shift b) (Pivots.Y b)

noncomputable def integerData (k : Kernels) (h : Comparisons) :
    Integral (tables standard) rationalRows where
  n := Pivots.extra
  r := Pivots.rank
  V := reference
  shift := Pivots.shift
  top := top
  Y := Pivots.Y
  N := parameter
  kernels := k
  blocks := by simp
  params := by simp
  nrows b := by simpa using sizes b
  cols b := (Nat.sub_le _ _).trans (sizes b)
  size := Pivots.total_size.trans_le (by decide)
  den := positive_den
  lower b i j := Nat.add_le_add (shift_le b i) (shift_le b j)
  upper _ _ _ := by norm_num [top]
  small := Pivots.kernel_size
  scale := h.scale
  gram := h.gram
  trace := h.trace

noncomputable def Reduction.witness (g : Reduction) (k : Kernels) (h : Comparisons) :
    Witness where
  dict := g.dict
  records := g.records
  steps := g.steps
  params := 539
  order := order5
  start := g.start
  minors := g.minors
  tape := g.tape
  valid := g.valid
  indices := g.indices
  raw := g.raw
  rows := rationalRows
  queries := g.queries
  recipes := g.recipes
  check := g.check
  integer := integerData k h

end Sic4.Anchor.Data

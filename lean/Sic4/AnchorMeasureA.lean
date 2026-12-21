import Sic4.AnchorDiagDigitsDataA
import Sic4.AnchorDiagDigitsData
import Sic4.AnchorSegments
import Mathlib.Tactic.Eval

/-! # Signed 416-bit rows of the diagonal target

Each 96-bit input digit carries a bias of 2^40. The recursion removes
that bias before packing the signed coefficients. The kernel checks the
cache against the input in groups of eight rows.
-/
namespace Sic4.Anchor.Data

open Finset Columns
set_option Elab.async false
set_option exponentiation.threshold 800
set_option maxHeartbeats 100000000
set_option maxRecDepth 8192

private def aDigit (z i : ℕ) : ℤ := (((z >>> (96*i)) % 2^96 : ℕ) : ℤ) - 2^40

private def aExpand : ℕ → ℕ → ℤ
  | 0, _ => 0
  | n+1, z => aDigit z 0 + (aExpand n (z >>> 96) <<< 416)

private theorem a_shift (z i : ℕ) : aDigit z (i+1) = aDigit (z >>> 96) i := by
  rw [aDigit, aDigit, show 96*(i+1) = 96+96*i by omega, Nat.shiftRight_add]

private theorem a_expand (n z : ℕ) :
    aExpand n z = Columns.join (fun j : Fin n => aDigit z j.val) := by
  induction n generalizing z with
  | zero => simp [aExpand, Columns.join]
  | succ n ih =>
    rw [aExpand, ih, Int.shiftLeft_eq, Columns.join, Columns.join, Fin.sum_univ_succ]
    simp only [Fin.val_succ, a_shift, Fin.val_zero, pow_zero, mul_one, sum_mul,
      pow_succ, Columns.base, mul_assoc]

private def sourceA (i : Fin 637) := aExpand 539 (DiagDigits.aRow i)

private theorem sourceA_ok (i : Fin 637) :
    sourceA i = Columns.join (fun a => DiagDigits.A i a) := a_expand _ _

private def cachedA : List (List ℤ) := eval%
  ((List.range 20).map fun i => (List.range 32).map fun j =>
    if h : 32*i+j < 637 then sourceA ⟨32*i+j,h⟩ else 0)

def a416 (i : Fin 637) : ℤ :=
  (cachedA.getD (i.val / 32) []).getD (i.val % 32) 0

private def agreesA (i : Fin 637) : Prop := a416 i = sourceA i

private instance (i) : Decidable (agreesA i) := by unfold agreesA; infer_instance

private theorem blockA0 : part agreesA 0 := by decide +kernel
private theorem blockA1 : part agreesA 1 := by decide +kernel
private theorem blockA2 : part agreesA 2 := by decide +kernel
private theorem blockA3 : part agreesA 3 := by decide +kernel
private theorem blockA4 : part agreesA 4 := by decide +kernel
private theorem blockA5 : part agreesA 5 := by decide +kernel
private theorem blockA6 : part agreesA 6 := by decide +kernel
private theorem blockA7 : part agreesA 7 := by decide +kernel
private theorem blockA8 : part agreesA 8 := by decide +kernel
private theorem blockA9 : part agreesA 9 := by decide +kernel
private theorem blockA10 : part agreesA 10 := by decide +kernel
private theorem blockA11 : part agreesA 11 := by decide +kernel
private theorem blockA12 : part agreesA 12 := by decide +kernel
private theorem blockA13 : part agreesA 13 := by decide +kernel
private theorem blockA14 : part agreesA 14 := by decide +kernel
private theorem blockA15 : part agreesA 15 := by decide +kernel
private theorem blockA16 : part agreesA 16 := by decide +kernel
private theorem blockA17 : part agreesA 17 := by decide +kernel
private theorem blockA18 : part agreesA 18 := by decide +kernel
private theorem blockA19 : part agreesA 19 := by decide +kernel
private theorem blockA20 : part agreesA 20 := by decide +kernel
private theorem blockA21 : part agreesA 21 := by decide +kernel
private theorem blockA22 : part agreesA 22 := by decide +kernel
private theorem blockA23 : part agreesA 23 := by decide +kernel
private theorem blockA24 : part agreesA 24 := by decide +kernel
private theorem blockA25 : part agreesA 25 := by decide +kernel
private theorem blockA26 : part agreesA 26 := by decide +kernel
private theorem blockA27 : part agreesA 27 := by decide +kernel
private theorem blockA28 : part agreesA 28 := by decide +kernel
private theorem blockA29 : part agreesA 29 := by decide +kernel
private theorem blockA30 : part agreesA 30 := by decide +kernel
private theorem blockA31 : part agreesA 31 := by decide +kernel
private theorem blockA32 : part agreesA 32 := by decide +kernel
private theorem blockA33 : part agreesA 33 := by decide +kernel
private theorem blockA34 : part agreesA 34 := by decide +kernel
private theorem blockA35 : part agreesA 35 := by decide +kernel
private theorem blockA36 : part agreesA 36 := by decide +kernel
private theorem blockA37 : part agreesA 37 := by decide +kernel
private theorem blockA38 : part agreesA 38 := by decide +kernel
private theorem blockA39 : part agreesA 39 := by decide +kernel
private theorem blockA40 : part agreesA 40 := by decide +kernel
private theorem blockA41 : part agreesA 41 := by decide +kernel
private theorem blockA42 : part agreesA 42 := by decide +kernel
private theorem blockA43 : part agreesA 43 := by decide +kernel
private theorem blockA44 : part agreesA 44 := by decide +kernel
private theorem blockA45 : part agreesA 45 := by decide +kernel
private theorem blockA46 : part agreesA 46 := by decide +kernel
private theorem blockA47 : part agreesA 47 := by decide +kernel
private theorem blockA48 : part agreesA 48 := by decide +kernel
private theorem blockA49 : part agreesA 49 := by decide +kernel
private theorem blockA50 : part agreesA 50 := by decide +kernel
private theorem blockA51 : part agreesA 51 := by decide +kernel
private theorem blockA52 : part agreesA 52 := by decide +kernel
private theorem blockA53 : part agreesA 53 := by decide +kernel
private theorem blockA54 : part agreesA 54 := by decide +kernel
private theorem blockA55 : part agreesA 55 := by decide +kernel
private theorem blockA56 : part agreesA 56 := by decide +kernel
private theorem blockA57 : part agreesA 57 := by decide +kernel
private theorem blockA58 : part agreesA 58 := by decide +kernel
private theorem blockA59 : part agreesA 59 := by decide +kernel
private theorem blockA60 : part agreesA 60 := by decide +kernel
private theorem blockA61 : part agreesA 61 := by decide +kernel
private theorem blockA62 : part agreesA 62 := by decide +kernel
private theorem blockA63 : part agreesA 63 := by decide +kernel
private theorem blockA64 : part agreesA 64 := by decide +kernel
private theorem blockA65 : part agreesA 65 := by decide +kernel
private theorem blockA66 : part agreesA 66 := by decide +kernel
private theorem blockA67 : part agreesA 67 := by decide +kernel
private theorem blockA68 : part agreesA 68 := by decide +kernel
private theorem blockA69 : part agreesA 69 := by decide +kernel
private theorem blockA70 : part agreesA 70 := by decide +kernel
private theorem blockA71 : part agreesA 71 := by decide +kernel
private theorem blockA72 : part agreesA 72 := by decide +kernel
private theorem blockA73 : part agreesA 73 := by decide +kernel
private theorem blockA74 : part agreesA 74 := by decide +kernel
private theorem blockA75 : part agreesA 75 := by decide +kernel
private theorem blockA76 : part agreesA 76 := by decide +kernel
private theorem blockA77 : part agreesA 77 := by decide +kernel
private theorem blockA78 : part agreesA 78 := by decide +kernel
private theorem blockA79 : part agreesA 79 := by decide +kernel

private theorem agree_all (i : Fin 637) : agreesA i := by
  refine all_parts agreesA ?_ i
  intro j
  fin_cases j
  · exact blockA0
  · exact blockA1
  · exact blockA2
  · exact blockA3
  · exact blockA4
  · exact blockA5
  · exact blockA6
  · exact blockA7
  · exact blockA8
  · exact blockA9
  · exact blockA10
  · exact blockA11
  · exact blockA12
  · exact blockA13
  · exact blockA14
  · exact blockA15
  · exact blockA16
  · exact blockA17
  · exact blockA18
  · exact blockA19
  · exact blockA20
  · exact blockA21
  · exact blockA22
  · exact blockA23
  · exact blockA24
  · exact blockA25
  · exact blockA26
  · exact blockA27
  · exact blockA28
  · exact blockA29
  · exact blockA30
  · exact blockA31
  · exact blockA32
  · exact blockA33
  · exact blockA34
  · exact blockA35
  · exact blockA36
  · exact blockA37
  · exact blockA38
  · exact blockA39
  · exact blockA40
  · exact blockA41
  · exact blockA42
  · exact blockA43
  · exact blockA44
  · exact blockA45
  · exact blockA46
  · exact blockA47
  · exact blockA48
  · exact blockA49
  · exact blockA50
  · exact blockA51
  · exact blockA52
  · exact blockA53
  · exact blockA54
  · exact blockA55
  · exact blockA56
  · exact blockA57
  · exact blockA58
  · exact blockA59
  · exact blockA60
  · exact blockA61
  · exact blockA62
  · exact blockA63
  · exact blockA64
  · exact blockA65
  · exact blockA66
  · exact blockA67
  · exact blockA68
  · exact blockA69
  · exact blockA70
  · exact blockA71
  · exact blockA72
  · exact blockA73
  · exact blockA74
  · exact blockA75
  · exact blockA76
  · exact blockA77
  · exact blockA78
  · exact blockA79

theorem a416_ok (i : Fin 637) : a416 i = Columns.join (fun a => DiagDigits.A i a) :=
  Eq.trans (agree_all i) (sourceA_ok i)

end Sic4.Anchor.Data

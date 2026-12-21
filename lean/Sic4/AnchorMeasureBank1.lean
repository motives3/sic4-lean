import Sic4.AnchorMeasureFast

/-! A bank of integral query rows. The kernel checks the candidate
integers against the rational rows and their 416-bit parameter expansion. -/
namespace Sic4.Anchor.Measure
open Data
set_option Elab.async false
set_option exponentiation.threshold 800
set_option maxHeartbeats 100000000
set_option maxRecDepth 8192

private def bank1 : List (List (List ℤ)) := eval%
  ((List.range 8).map fun d => (List.range 8).map fun u =>
    (List.range 16).map fun j => quick (1024*1 + 128*d + 16*u + j))

def cache1 (t : ℕ) : ℤ :=
  ((bank1.getD (t / 128) []).getD (t / 16 % 8) []).getD (t % 16) 0

def fit1 (j : ℕ) : Prop :=
  ∀ i : Fin 32, cache1 (32*j+i.val) = quick (1024*1+(32*j+i.val))

instance (j) : Decidable (fit1 j) := by unfold fit1; infer_instance

private theorem row1_0 : fit1 0 := by decide +kernel
private theorem row1_1 : fit1 1 := by decide +kernel
private theorem row1_2 : fit1 2 := by decide +kernel
private theorem row1_3 : fit1 3 := by decide +kernel
private theorem row1_4 : fit1 4 := by decide +kernel
private theorem row1_5 : fit1 5 := by decide +kernel
private theorem row1_6 : fit1 6 := by decide +kernel
private theorem row1_7 : fit1 7 := by decide +kernel
private theorem row1_8 : fit1 8 := by decide +kernel
private theorem row1_9 : fit1 9 := by decide +kernel
private theorem row1_10 : fit1 10 := by decide +kernel
private theorem row1_11 : fit1 11 := by decide +kernel
private theorem row1_12 : fit1 12 := by decide +kernel
private theorem row1_13 : fit1 13 := by decide +kernel
private theorem row1_14 : fit1 14 := by decide +kernel
private theorem row1_15 : fit1 15 := by decide +kernel
private theorem row1_16 : fit1 16 := by decide +kernel
private theorem row1_17 : fit1 17 := by decide +kernel
private theorem row1_18 : fit1 18 := by decide +kernel
private theorem row1_19 : fit1 19 := by decide +kernel
private theorem row1_20 : fit1 20 := by decide +kernel
private theorem row1_21 : fit1 21 := by decide +kernel
private theorem row1_22 : fit1 22 := by decide +kernel
private theorem row1_23 : fit1 23 := by decide +kernel
private theorem row1_24 : fit1 24 := by decide +kernel
private theorem row1_25 : fit1 25 := by decide +kernel
private theorem row1_26 : fit1 26 := by decide +kernel
private theorem row1_27 : fit1 27 := by decide +kernel
private theorem row1_28 : fit1 28 := by decide +kernel
private theorem row1_29 : fit1 29 := by decide +kernel
private theorem row1_30 : fit1 30 := by decide +kernel
private theorem row1_31 : fit1 31 := by decide +kernel

theorem cached1 (t : ℕ) (ht : t < 1024) :
    cache1 t = code param416 (1024*1 + t) := by
  have chunks (j : Fin 32) : fit1 j.val := by
    fin_cases j
    · exact row1_0
    · exact row1_1
    · exact row1_2
    · exact row1_3
    · exact row1_4
    · exact row1_5
    · exact row1_6
    · exact row1_7
    · exact row1_8
    · exact row1_9
    · exact row1_10
    · exact row1_11
    · exact row1_12
    · exact row1_13
    · exact row1_14
    · exact row1_15
    · exact row1_16
    · exact row1_17
    · exact row1_18
    · exact row1_19
    · exact row1_20
    · exact row1_21
    · exact row1_22
    · exact row1_23
    · exact row1_24
    · exact row1_25
    · exact row1_26
    · exact row1_27
    · exact row1_28
    · exact row1_29
    · exact row1_30
    · exact row1_31
  have e := chunks ⟨t/32,by omega⟩ ⟨t%32,by omega⟩
  have eq : 32 * (t/32)+t%32 = t := by omega
  simpa only [eq,quick_eq] using e

end Sic4.Anchor.Measure

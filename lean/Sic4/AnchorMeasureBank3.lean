import Sic4.AnchorMeasureFast

/-! A bank of integral query rows. The kernel checks the candidate
integers against the rational rows and their 416-bit parameter expansion. -/
namespace Sic4.Anchor.Measure
open Data
set_option Elab.async false
set_option exponentiation.threshold 800
set_option maxHeartbeats 100000000
set_option maxRecDepth 8192

private def bank3 : List (List (List ℤ)) := eval%
  ((List.range 8).map fun d => (List.range 8).map fun u =>
    (List.range 16).map fun j => quick (1024*3 + 128*d + 16*u + j))

def cache3 (t : ℕ) : ℤ :=
  ((bank3.getD (t / 128) []).getD (t / 16 % 8) []).getD (t % 16) 0

def fit3 (j : ℕ) : Prop :=
  ∀ i : Fin 32, cache3 (32*j+i.val) = quick (1024*3+(32*j+i.val))

instance (j) : Decidable (fit3 j) := by unfold fit3; infer_instance

private theorem row3_0 : fit3 0 := by decide +kernel
private theorem row3_1 : fit3 1 := by decide +kernel
private theorem row3_2 : fit3 2 := by decide +kernel
private theorem row3_3 : fit3 3 := by decide +kernel
private theorem row3_4 : fit3 4 := by decide +kernel
private theorem row3_5 : fit3 5 := by decide +kernel
private theorem row3_6 : fit3 6 := by decide +kernel
private theorem row3_7 : fit3 7 := by decide +kernel
private theorem row3_8 : fit3 8 := by decide +kernel
private theorem row3_9 : fit3 9 := by decide +kernel
private theorem row3_10 : fit3 10 := by decide +kernel
private theorem row3_11 : fit3 11 := by decide +kernel
private theorem row3_12 : fit3 12 := by decide +kernel
private theorem row3_13 : fit3 13 := by decide +kernel
private theorem row3_14 : fit3 14 := by decide +kernel
private theorem row3_15 : fit3 15 := by decide +kernel
private theorem row3_16 : fit3 16 := by decide +kernel
private theorem row3_17 : fit3 17 := by decide +kernel
private theorem row3_18 : fit3 18 := by decide +kernel
private theorem row3_19 : fit3 19 := by decide +kernel
private theorem row3_20 : fit3 20 := by decide +kernel
private theorem row3_21 : fit3 21 := by decide +kernel
private theorem row3_22 : fit3 22 := by decide +kernel
private theorem row3_23 : fit3 23 := by decide +kernel
private theorem row3_24 : fit3 24 := by decide +kernel
private theorem row3_25 : fit3 25 := by decide +kernel
private theorem row3_26 : fit3 26 := by decide +kernel
private theorem row3_27 : fit3 27 := by decide +kernel
private theorem row3_28 : fit3 28 := by decide +kernel
private theorem row3_29 : fit3 29 := by decide +kernel
private theorem row3_30 : fit3 30 := by decide +kernel
private theorem row3_31 : fit3 31 := by decide +kernel

theorem cached3 (t : ℕ) (ht : t < 1024) :
    cache3 t = code param416 (1024*3 + t) := by
  have chunks (j : Fin 32) : fit3 j.val := by
    fin_cases j
    · exact row3_0
    · exact row3_1
    · exact row3_2
    · exact row3_3
    · exact row3_4
    · exact row3_5
    · exact row3_6
    · exact row3_7
    · exact row3_8
    · exact row3_9
    · exact row3_10
    · exact row3_11
    · exact row3_12
    · exact row3_13
    · exact row3_14
    · exact row3_15
    · exact row3_16
    · exact row3_17
    · exact row3_18
    · exact row3_19
    · exact row3_20
    · exact row3_21
    · exact row3_22
    · exact row3_23
    · exact row3_24
    · exact row3_25
    · exact row3_26
    · exact row3_27
    · exact row3_28
    · exact row3_29
    · exact row3_30
    · exact row3_31
  have e := chunks ⟨t/32,by omega⟩ ⟨t%32,by omega⟩
  have eq : 32 * (t/32)+t%32 = t := by omega
  simpa only [eq,quick_eq] using e

end Sic4.Anchor.Measure

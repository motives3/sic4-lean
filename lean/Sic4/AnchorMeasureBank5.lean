import Sic4.AnchorMeasureFast

/-! A bank of integral query rows. The kernel checks the candidate
integers against the rational rows and their 416-bit parameter expansion. -/
namespace Sic4.Anchor.Measure
open Data
set_option Elab.async false
set_option exponentiation.threshold 800
set_option maxHeartbeats 100000000
set_option maxRecDepth 8192

private def bank5 : List (List (List ℤ)) := eval%
  ((List.range 8).map fun d => (List.range 8).map fun u =>
    (List.range 16).map fun j => quick (1024*5 + 128*d + 16*u + j))

def cache5 (t : ℕ) : ℤ :=
  ((bank5.getD (t / 128) []).getD (t / 16 % 8) []).getD (t % 16) 0

def fit5 (j : ℕ) : Prop :=
  ∀ i : Fin 32, cache5 (32*j+i.val) = quick (1024*5+(32*j+i.val))

instance (j) : Decidable (fit5 j) := by unfold fit5; infer_instance

private theorem row5_0 : fit5 0 := by decide +kernel
private theorem row5_1 : fit5 1 := by decide +kernel
private theorem row5_2 : fit5 2 := by decide +kernel
private theorem row5_3 : fit5 3 := by decide +kernel
private theorem row5_4 : fit5 4 := by decide +kernel
private theorem row5_5 : fit5 5 := by decide +kernel
private theorem row5_6 : fit5 6 := by decide +kernel
private theorem row5_7 : fit5 7 := by decide +kernel
private theorem row5_8 : fit5 8 := by decide +kernel
private theorem row5_9 : fit5 9 := by decide +kernel
private theorem row5_10 : fit5 10 := by decide +kernel
private theorem row5_11 : fit5 11 := by decide +kernel
private theorem row5_12 : fit5 12 := by decide +kernel
private theorem row5_13 : fit5 13 := by decide +kernel
private theorem row5_14 : fit5 14 := by decide +kernel
private theorem row5_15 : fit5 15 := by decide +kernel
private theorem row5_16 : fit5 16 := by decide +kernel
private theorem row5_17 : fit5 17 := by decide +kernel
private theorem row5_18 : fit5 18 := by decide +kernel
private theorem row5_19 : fit5 19 := by decide +kernel
private theorem row5_20 : fit5 20 := by decide +kernel
private theorem row5_21 : fit5 21 := by decide +kernel
private theorem row5_22 : fit5 22 := by decide +kernel
private theorem row5_23 : fit5 23 := by decide +kernel
private theorem row5_24 : fit5 24 := by decide +kernel
private theorem row5_25 : fit5 25 := by decide +kernel
private theorem row5_26 : fit5 26 := by decide +kernel
private theorem row5_27 : fit5 27 := by decide +kernel
private theorem row5_28 : fit5 28 := by decide +kernel
private theorem row5_29 : fit5 29 := by decide +kernel
private theorem row5_30 : fit5 30 := by decide +kernel
private theorem row5_31 : fit5 31 := by decide +kernel

theorem cached5 (t : ℕ) (ht : t < 1024) :
    cache5 t = code param416 (1024*5 + t) := by
  have chunks (j : Fin 32) : fit5 j.val := by
    fin_cases j
    · exact row5_0
    · exact row5_1
    · exact row5_2
    · exact row5_3
    · exact row5_4
    · exact row5_5
    · exact row5_6
    · exact row5_7
    · exact row5_8
    · exact row5_9
    · exact row5_10
    · exact row5_11
    · exact row5_12
    · exact row5_13
    · exact row5_14
    · exact row5_15
    · exact row5_16
    · exact row5_17
    · exact row5_18
    · exact row5_19
    · exact row5_20
    · exact row5_21
    · exact row5_22
    · exact row5_23
    · exact row5_24
    · exact row5_25
    · exact row5_26
    · exact row5_27
    · exact row5_28
    · exact row5_29
    · exact row5_30
    · exact row5_31
  have e := chunks ⟨t/32,by omega⟩ ⟨t%32,by omega⟩
  have eq : 32 * (t/32)+t%32 = t := by omega
  simpa only [eq,quick_eq] using e

end Sic4.Anchor.Measure

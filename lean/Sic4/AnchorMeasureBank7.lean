import Sic4.AnchorMeasureFast

/-! A bank of integral query rows. The kernel checks the candidate
integers against the rational rows and their 416-bit parameter expansion. -/
namespace Sic4.Anchor.Measure
open Data
set_option Elab.async false
set_option exponentiation.threshold 800
set_option maxHeartbeats 100000000
set_option maxRecDepth 8192

private def bank7 : List (List (List ℤ)) := eval%
  ((List.range 8).map fun d => (List.range 8).map fun u =>
    (List.range 16).map fun j => quick (1024*7 + 128*d + 16*u + j))

def cache7 (t : ℕ) : ℤ :=
  ((bank7.getD (t / 128) []).getD (t / 16 % 8) []).getD (t % 16) 0

def fit7 (j : ℕ) : Prop :=
  ∀ i : Fin 32, cache7 (32*j+i.val) = quick (1024*7+(32*j+i.val))

instance (j) : Decidable (fit7 j) := by unfold fit7; infer_instance

private theorem row7_0 : fit7 0 := by decide +kernel
private theorem row7_1 : fit7 1 := by decide +kernel
private theorem row7_2 : fit7 2 := by decide +kernel
private theorem row7_3 : fit7 3 := by decide +kernel
private theorem row7_4 : fit7 4 := by decide +kernel
private theorem row7_5 : fit7 5 := by decide +kernel
private theorem row7_6 : fit7 6 := by decide +kernel
private theorem row7_7 : fit7 7 := by decide +kernel
private theorem row7_8 : fit7 8 := by decide +kernel
private theorem row7_9 : fit7 9 := by decide +kernel
private theorem row7_10 : fit7 10 := by decide +kernel
private theorem row7_11 : fit7 11 := by decide +kernel
private theorem row7_12 : fit7 12 := by decide +kernel
private theorem row7_13 : fit7 13 := by decide +kernel
private theorem row7_14 : fit7 14 := by decide +kernel
private theorem row7_15 : fit7 15 := by decide +kernel
private theorem row7_16 : fit7 16 := by decide +kernel
private theorem row7_17 : fit7 17 := by decide +kernel
private theorem row7_18 : fit7 18 := by decide +kernel
private theorem row7_19 : fit7 19 := by decide +kernel
private theorem row7_20 : fit7 20 := by decide +kernel
private theorem row7_21 : fit7 21 := by decide +kernel
private theorem row7_22 : fit7 22 := by decide +kernel
private theorem row7_23 : fit7 23 := by decide +kernel
private theorem row7_24 : fit7 24 := by decide +kernel
private theorem row7_25 : fit7 25 := by decide +kernel
private theorem row7_26 : fit7 26 := by decide +kernel
private theorem row7_27 : fit7 27 := by decide +kernel
private theorem row7_28 : fit7 28 := by decide +kernel
private theorem row7_29 : fit7 29 := by decide +kernel
private theorem row7_30 : fit7 30 := by decide +kernel
private theorem row7_31 : fit7 31 := by decide +kernel

theorem cached7 (t : ℕ) (ht : t < 1024) :
    cache7 t = code param416 (1024*7 + t) := by
  have chunks (j : Fin 32) : fit7 j.val := by
    fin_cases j
    · exact row7_0
    · exact row7_1
    · exact row7_2
    · exact row7_3
    · exact row7_4
    · exact row7_5
    · exact row7_6
    · exact row7_7
    · exact row7_8
    · exact row7_9
    · exact row7_10
    · exact row7_11
    · exact row7_12
    · exact row7_13
    · exact row7_14
    · exact row7_15
    · exact row7_16
    · exact row7_17
    · exact row7_18
    · exact row7_19
    · exact row7_20
    · exact row7_21
    · exact row7_22
    · exact row7_23
    · exact row7_24
    · exact row7_25
    · exact row7_26
    · exact row7_27
    · exact row7_28
    · exact row7_29
    · exact row7_30
    · exact row7_31
  have e := chunks ⟨t/32,by omega⟩ ⟨t%32,by omega⟩
  have eq : 32 * (t/32)+t%32 = t := by omega
  simpa only [eq,quick_eq] using e

end Sic4.Anchor.Measure

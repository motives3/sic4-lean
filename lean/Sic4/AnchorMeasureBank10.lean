import Sic4.AnchorMeasureFast

/-! A bank of integral query rows. The kernel checks the candidate
integers against the rational rows and their 416-bit parameter expansion. -/
namespace Sic4.Anchor.Measure
open Data
set_option Elab.async false
set_option exponentiation.threshold 800
set_option maxHeartbeats 100000000
set_option maxRecDepth 8192

private def bank10 : List (List (List ℤ)) := eval%
  ((List.range 8).map fun d => (List.range 8).map fun u =>
    (List.range 16).map fun j => quick (1024*10 + 128*d + 16*u + j))

def cache10 (t : ℕ) : ℤ :=
  ((bank10.getD (t / 128) []).getD (t / 16 % 8) []).getD (t % 16) 0

def fit10 (j : ℕ) : Prop :=
  ∀ i : Fin 32, cache10 (32*j+i.val) = quick (1024*10+(32*j+i.val))

instance (j) : Decidable (fit10 j) := by unfold fit10; infer_instance

private theorem row10_0 : fit10 0 := by decide +kernel
private theorem row10_1 : fit10 1 := by decide +kernel
private theorem row10_2 : fit10 2 := by decide +kernel
private theorem row10_3 : fit10 3 := by decide +kernel
private theorem row10_4 : fit10 4 := by decide +kernel
private theorem row10_5 : fit10 5 := by decide +kernel
private theorem row10_6 : fit10 6 := by decide +kernel
private theorem row10_7 : fit10 7 := by decide +kernel
private theorem row10_8 : fit10 8 := by decide +kernel
private theorem row10_9 : fit10 9 := by decide +kernel
private theorem row10_10 : fit10 10 := by decide +kernel
private theorem row10_11 : fit10 11 := by decide +kernel
private theorem row10_12 : fit10 12 := by decide +kernel
private theorem row10_13 : fit10 13 := by decide +kernel
private theorem row10_14 : fit10 14 := by decide +kernel
private theorem row10_15 : fit10 15 := by decide +kernel
private theorem row10_16 : fit10 16 := by decide +kernel
private theorem row10_17 : fit10 17 := by decide +kernel
private theorem row10_18 : fit10 18 := by decide +kernel
private theorem row10_19 : fit10 19 := by decide +kernel
private theorem row10_20 : fit10 20 := by decide +kernel
private theorem row10_21 : fit10 21 := by decide +kernel
private theorem row10_22 : fit10 22 := by decide +kernel
private theorem row10_23 : fit10 23 := by decide +kernel
private theorem row10_24 : fit10 24 := by decide +kernel
private theorem row10_25 : fit10 25 := by decide +kernel
private theorem row10_26 : fit10 26 := by decide +kernel
private theorem row10_27 : fit10 27 := by decide +kernel
private theorem row10_28 : fit10 28 := by decide +kernel
private theorem row10_29 : fit10 29 := by decide +kernel
private theorem row10_30 : fit10 30 := by decide +kernel
private theorem row10_31 : fit10 31 := by decide +kernel

theorem cached10 (t : ℕ) (ht : t < 1024) :
    cache10 t = code param416 (1024*10 + t) := by
  have chunks (j : Fin 32) : fit10 j.val := by
    fin_cases j
    · exact row10_0
    · exact row10_1
    · exact row10_2
    · exact row10_3
    · exact row10_4
    · exact row10_5
    · exact row10_6
    · exact row10_7
    · exact row10_8
    · exact row10_9
    · exact row10_10
    · exact row10_11
    · exact row10_12
    · exact row10_13
    · exact row10_14
    · exact row10_15
    · exact row10_16
    · exact row10_17
    · exact row10_18
    · exact row10_19
    · exact row10_20
    · exact row10_21
    · exact row10_22
    · exact row10_23
    · exact row10_24
    · exact row10_25
    · exact row10_26
    · exact row10_27
    · exact row10_28
    · exact row10_29
    · exact row10_30
    · exact row10_31
  have e := chunks ⟨t/32,by omega⟩ ⟨t%32,by omega⟩
  have eq : 32 * (t/32)+t%32 = t := by omega
  simpa only [eq,quick_eq] using e

end Sic4.Anchor.Measure

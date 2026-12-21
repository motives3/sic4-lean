import Sic4.AnchorMeasureFast

/-! A bank of integral query rows. The kernel checks the candidate
integers against the rational rows and their 416-bit parameter expansion. -/
namespace Sic4.Anchor.Measure
open Data
set_option Elab.async false
set_option exponentiation.threshold 800
set_option maxHeartbeats 100000000
set_option maxRecDepth 8192

private def bank0 : List (List (List ℤ)) := eval%
  ((List.range 8).map fun d => (List.range 8).map fun u =>
    (List.range 16).map fun j => quick (1024*0 + 128*d + 16*u + j))

def cache0 (t : ℕ) : ℤ :=
  ((bank0.getD (t / 128) []).getD (t / 16 % 8) []).getD (t % 16) 0

def fit0 (j : ℕ) : Prop :=
  ∀ i : Fin 32, cache0 (32*j+i.val) = quick (1024*0+(32*j+i.val))

instance (j) : Decidable (fit0 j) := by unfold fit0; infer_instance

private theorem row0_0 : fit0 0 := by decide +kernel
private theorem row0_1 : fit0 1 := by decide +kernel
private theorem row0_2 : fit0 2 := by decide +kernel
private theorem row0_3 : fit0 3 := by decide +kernel
private theorem row0_4 : fit0 4 := by decide +kernel
private theorem row0_5 : fit0 5 := by decide +kernel
private theorem row0_6 : fit0 6 := by decide +kernel
private theorem row0_7 : fit0 7 := by decide +kernel
private theorem row0_8 : fit0 8 := by decide +kernel
private theorem row0_9 : fit0 9 := by decide +kernel
private theorem row0_10 : fit0 10 := by decide +kernel
private theorem row0_11 : fit0 11 := by decide +kernel
private theorem row0_12 : fit0 12 := by decide +kernel
private theorem row0_13 : fit0 13 := by decide +kernel
private theorem row0_14 : fit0 14 := by decide +kernel
private theorem row0_15 : fit0 15 := by decide +kernel
private theorem row0_16 : fit0 16 := by decide +kernel
private theorem row0_17 : fit0 17 := by decide +kernel
private theorem row0_18 : fit0 18 := by decide +kernel
private theorem row0_19 : fit0 19 := by decide +kernel
private theorem row0_20 : fit0 20 := by decide +kernel
private theorem row0_21 : fit0 21 := by decide +kernel
private theorem row0_22 : fit0 22 := by decide +kernel
private theorem row0_23 : fit0 23 := by decide +kernel
private theorem row0_24 : fit0 24 := by decide +kernel
private theorem row0_25 : fit0 25 := by decide +kernel
private theorem row0_26 : fit0 26 := by decide +kernel
private theorem row0_27 : fit0 27 := by decide +kernel
private theorem row0_28 : fit0 28 := by decide +kernel
private theorem row0_29 : fit0 29 := by decide +kernel
private theorem row0_30 : fit0 30 := by decide +kernel
private theorem row0_31 : fit0 31 := by decide +kernel

theorem cached0 (t : ℕ) (ht : t < 1024) :
    cache0 t = code param416 (1024*0 + t) := by
  have chunks (j : Fin 32) : fit0 j.val := by
    fin_cases j
    · exact row0_0
    · exact row0_1
    · exact row0_2
    · exact row0_3
    · exact row0_4
    · exact row0_5
    · exact row0_6
    · exact row0_7
    · exact row0_8
    · exact row0_9
    · exact row0_10
    · exact row0_11
    · exact row0_12
    · exact row0_13
    · exact row0_14
    · exact row0_15
    · exact row0_16
    · exact row0_17
    · exact row0_18
    · exact row0_19
    · exact row0_20
    · exact row0_21
    · exact row0_22
    · exact row0_23
    · exact row0_24
    · exact row0_25
    · exact row0_26
    · exact row0_27
    · exact row0_28
    · exact row0_29
    · exact row0_30
    · exact row0_31
  have e := chunks ⟨t/32,by omega⟩ ⟨t%32,by omega⟩
  have eq : 32 * (t/32)+t%32 = t := by omega
  simpa only [eq,quick_eq] using e

end Sic4.Anchor.Measure

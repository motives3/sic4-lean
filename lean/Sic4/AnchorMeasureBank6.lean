import Sic4.AnchorMeasureFast

/-! A bank of integral query rows. The kernel checks the candidate
integers against the rational rows and their 416-bit parameter expansion. -/
namespace Sic4.Anchor.Measure
open Data
set_option Elab.async false
set_option exponentiation.threshold 800
set_option maxHeartbeats 100000000
set_option maxRecDepth 8192

private def bank6 : List (List (List ℤ)) := eval%
  ((List.range 8).map fun d => (List.range 8).map fun u =>
    (List.range 16).map fun j => quick (1024*6 + 128*d + 16*u + j))

def cache6 (t : ℕ) : ℤ :=
  ((bank6.getD (t / 128) []).getD (t / 16 % 8) []).getD (t % 16) 0

def fit6 (j : ℕ) : Prop :=
  ∀ i : Fin 32, cache6 (32*j+i.val) = quick (1024*6+(32*j+i.val))

instance (j) : Decidable (fit6 j) := by unfold fit6; infer_instance

private theorem row6_0 : fit6 0 := by decide +kernel
private theorem row6_1 : fit6 1 := by decide +kernel
private theorem row6_2 : fit6 2 := by decide +kernel
private theorem row6_3 : fit6 3 := by decide +kernel
private theorem row6_4 : fit6 4 := by decide +kernel
private theorem row6_5 : fit6 5 := by decide +kernel
private theorem row6_6 : fit6 6 := by decide +kernel
private theorem row6_7 : fit6 7 := by decide +kernel
private theorem row6_8 : fit6 8 := by decide +kernel
private theorem row6_9 : fit6 9 := by decide +kernel
private theorem row6_10 : fit6 10 := by decide +kernel
private theorem row6_11 : fit6 11 := by decide +kernel
private theorem row6_12 : fit6 12 := by decide +kernel
private theorem row6_13 : fit6 13 := by decide +kernel
private theorem row6_14 : fit6 14 := by decide +kernel
private theorem row6_15 : fit6 15 := by decide +kernel
private theorem row6_16 : fit6 16 := by decide +kernel
private theorem row6_17 : fit6 17 := by decide +kernel
private theorem row6_18 : fit6 18 := by decide +kernel
private theorem row6_19 : fit6 19 := by decide +kernel
private theorem row6_20 : fit6 20 := by decide +kernel
private theorem row6_21 : fit6 21 := by decide +kernel
private theorem row6_22 : fit6 22 := by decide +kernel
private theorem row6_23 : fit6 23 := by decide +kernel
private theorem row6_24 : fit6 24 := by decide +kernel
private theorem row6_25 : fit6 25 := by decide +kernel
private theorem row6_26 : fit6 26 := by decide +kernel
private theorem row6_27 : fit6 27 := by decide +kernel
private theorem row6_28 : fit6 28 := by decide +kernel
private theorem row6_29 : fit6 29 := by decide +kernel
private theorem row6_30 : fit6 30 := by decide +kernel
private theorem row6_31 : fit6 31 := by decide +kernel

theorem cached6 (t : ℕ) (ht : t < 1024) :
    cache6 t = code param416 (1024*6 + t) := by
  have chunks (j : Fin 32) : fit6 j.val := by
    fin_cases j
    · exact row6_0
    · exact row6_1
    · exact row6_2
    · exact row6_3
    · exact row6_4
    · exact row6_5
    · exact row6_6
    · exact row6_7
    · exact row6_8
    · exact row6_9
    · exact row6_10
    · exact row6_11
    · exact row6_12
    · exact row6_13
    · exact row6_14
    · exact row6_15
    · exact row6_16
    · exact row6_17
    · exact row6_18
    · exact row6_19
    · exact row6_20
    · exact row6_21
    · exact row6_22
    · exact row6_23
    · exact row6_24
    · exact row6_25
    · exact row6_26
    · exact row6_27
    · exact row6_28
    · exact row6_29
    · exact row6_30
    · exact row6_31
  have e := chunks ⟨t/32,by omega⟩ ⟨t%32,by omega⟩
  have eq : 32 * (t/32)+t%32 = t := by omega
  simpa only [eq,quick_eq] using e

end Sic4.Anchor.Measure

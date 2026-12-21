import Sic4.AnchorMeasureFast

/-! A bank of integral query rows. The kernel checks the candidate
integers against the rational rows and their 416-bit parameter expansion. -/
namespace Sic4.Anchor.Measure
open Data
set_option Elab.async false
set_option exponentiation.threshold 800
set_option maxHeartbeats 100000000
set_option maxRecDepth 8192

private def bank2 : List (List (List ℤ)) := eval%
  ((List.range 8).map fun d => (List.range 8).map fun u =>
    (List.range 16).map fun j => quick (1024*2 + 128*d + 16*u + j))

def cache2 (t : ℕ) : ℤ :=
  ((bank2.getD (t / 128) []).getD (t / 16 % 8) []).getD (t % 16) 0

def fit2 (j : ℕ) : Prop :=
  ∀ i : Fin 32, cache2 (32*j+i.val) = quick (1024*2+(32*j+i.val))

instance (j) : Decidable (fit2 j) := by unfold fit2; infer_instance

private theorem row2_0 : fit2 0 := by decide +kernel
private theorem row2_1 : fit2 1 := by decide +kernel
private theorem row2_2 : fit2 2 := by decide +kernel
private theorem row2_3 : fit2 3 := by decide +kernel
private theorem row2_4 : fit2 4 := by decide +kernel
private theorem row2_5 : fit2 5 := by decide +kernel
private theorem row2_6 : fit2 6 := by decide +kernel
private theorem row2_7 : fit2 7 := by decide +kernel
private theorem row2_8 : fit2 8 := by decide +kernel
private theorem row2_9 : fit2 9 := by decide +kernel
private theorem row2_10 : fit2 10 := by decide +kernel
private theorem row2_11 : fit2 11 := by decide +kernel
private theorem row2_12 : fit2 12 := by decide +kernel
private theorem row2_13 : fit2 13 := by decide +kernel
private theorem row2_14 : fit2 14 := by decide +kernel
private theorem row2_15 : fit2 15 := by decide +kernel
private theorem row2_16 : fit2 16 := by decide +kernel
private theorem row2_17 : fit2 17 := by decide +kernel
private theorem row2_18 : fit2 18 := by decide +kernel
private theorem row2_19 : fit2 19 := by decide +kernel
private theorem row2_20 : fit2 20 := by decide +kernel
private theorem row2_21 : fit2 21 := by decide +kernel
private theorem row2_22 : fit2 22 := by decide +kernel
private theorem row2_23 : fit2 23 := by decide +kernel
private theorem row2_24 : fit2 24 := by decide +kernel
private theorem row2_25 : fit2 25 := by decide +kernel
private theorem row2_26 : fit2 26 := by decide +kernel
private theorem row2_27 : fit2 27 := by decide +kernel
private theorem row2_28 : fit2 28 := by decide +kernel
private theorem row2_29 : fit2 29 := by decide +kernel
private theorem row2_30 : fit2 30 := by decide +kernel
private theorem row2_31 : fit2 31 := by decide +kernel

theorem cached2 (t : ℕ) (ht : t < 1024) :
    cache2 t = code param416 (1024*2 + t) := by
  have chunks (j : Fin 32) : fit2 j.val := by
    fin_cases j
    · exact row2_0
    · exact row2_1
    · exact row2_2
    · exact row2_3
    · exact row2_4
    · exact row2_5
    · exact row2_6
    · exact row2_7
    · exact row2_8
    · exact row2_9
    · exact row2_10
    · exact row2_11
    · exact row2_12
    · exact row2_13
    · exact row2_14
    · exact row2_15
    · exact row2_16
    · exact row2_17
    · exact row2_18
    · exact row2_19
    · exact row2_20
    · exact row2_21
    · exact row2_22
    · exact row2_23
    · exact row2_24
    · exact row2_25
    · exact row2_26
    · exact row2_27
    · exact row2_28
    · exact row2_29
    · exact row2_30
    · exact row2_31
  have e := chunks ⟨t/32,by omega⟩ ⟨t%32,by omega⟩
  have eq : 32 * (t/32)+t%32 = t := by omega
  simpa only [eq,quick_eq] using e

end Sic4.Anchor.Measure

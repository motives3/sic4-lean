import Sic4.AnchorMeasureFast

/-! A bank of integral query rows. The kernel checks the candidate
integers against the rational rows and their 416-bit parameter expansion. -/
namespace Sic4.Anchor.Measure
open Data
set_option Elab.async false
set_option exponentiation.threshold 800
set_option maxHeartbeats 100000000
set_option maxRecDepth 8192

private def bank8 : List (List (List ℤ)) := eval%
  ((List.range 8).map fun d => (List.range 8).map fun u =>
    (List.range 16).map fun j => quick (1024*8 + 128*d + 16*u + j))

def cache8 (t : ℕ) : ℤ :=
  ((bank8.getD (t / 128) []).getD (t / 16 % 8) []).getD (t % 16) 0

def fit8 (j : ℕ) : Prop :=
  ∀ i : Fin 32, cache8 (32*j+i.val) = quick (1024*8+(32*j+i.val))

instance (j) : Decidable (fit8 j) := by unfold fit8; infer_instance

private theorem row8_0 : fit8 0 := by decide +kernel
private theorem row8_1 : fit8 1 := by decide +kernel
private theorem row8_2 : fit8 2 := by decide +kernel
private theorem row8_3 : fit8 3 := by decide +kernel
private theorem row8_4 : fit8 4 := by decide +kernel
private theorem row8_5 : fit8 5 := by decide +kernel
private theorem row8_6 : fit8 6 := by decide +kernel
private theorem row8_7 : fit8 7 := by decide +kernel
private theorem row8_8 : fit8 8 := by decide +kernel
private theorem row8_9 : fit8 9 := by decide +kernel
private theorem row8_10 : fit8 10 := by decide +kernel
private theorem row8_11 : fit8 11 := by decide +kernel
private theorem row8_12 : fit8 12 := by decide +kernel
private theorem row8_13 : fit8 13 := by decide +kernel
private theorem row8_14 : fit8 14 := by decide +kernel
private theorem row8_15 : fit8 15 := by decide +kernel
private theorem row8_16 : fit8 16 := by decide +kernel
private theorem row8_17 : fit8 17 := by decide +kernel
private theorem row8_18 : fit8 18 := by decide +kernel
private theorem row8_19 : fit8 19 := by decide +kernel
private theorem row8_20 : fit8 20 := by decide +kernel
private theorem row8_21 : fit8 21 := by decide +kernel
private theorem row8_22 : fit8 22 := by decide +kernel
private theorem row8_23 : fit8 23 := by decide +kernel
private theorem row8_24 : fit8 24 := by decide +kernel
private theorem row8_25 : fit8 25 := by decide +kernel
private theorem row8_26 : fit8 26 := by decide +kernel
private theorem row8_27 : fit8 27 := by decide +kernel
private theorem row8_28 : fit8 28 := by decide +kernel
private theorem row8_29 : fit8 29 := by decide +kernel
private theorem row8_30 : fit8 30 := by decide +kernel
private theorem row8_31 : fit8 31 := by decide +kernel

theorem cached8 (t : ℕ) (ht : t < 1024) :
    cache8 t = code param416 (1024*8 + t) := by
  have chunks (j : Fin 32) : fit8 j.val := by
    fin_cases j
    · exact row8_0
    · exact row8_1
    · exact row8_2
    · exact row8_3
    · exact row8_4
    · exact row8_5
    · exact row8_6
    · exact row8_7
    · exact row8_8
    · exact row8_9
    · exact row8_10
    · exact row8_11
    · exact row8_12
    · exact row8_13
    · exact row8_14
    · exact row8_15
    · exact row8_16
    · exact row8_17
    · exact row8_18
    · exact row8_19
    · exact row8_20
    · exact row8_21
    · exact row8_22
    · exact row8_23
    · exact row8_24
    · exact row8_25
    · exact row8_26
    · exact row8_27
    · exact row8_28
    · exact row8_29
    · exact row8_30
    · exact row8_31
  have e := chunks ⟨t/32,by omega⟩ ⟨t%32,by omega⟩
  have eq : 32 * (t/32)+t%32 = t := by omega
  simpa only [eq,quick_eq] using e

end Sic4.Anchor.Measure

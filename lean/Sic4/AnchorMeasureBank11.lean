import Sic4.AnchorMeasureFast

/-! A bank of integral query rows. The kernel checks the candidate
integers against the rational rows and their 416-bit parameter expansion. -/
namespace Sic4.Anchor.Measure
open Data
set_option Elab.async false
set_option exponentiation.threshold 800
set_option maxHeartbeats 100000000
set_option maxRecDepth 8192

private def bank11 : List (List (List ℤ)) := eval%
  ((List.range 8).map fun d => (List.range 8).map fun u =>
    (List.range 16).map fun j => quick (1024*11 + 128*d + 16*u + j))

def cache11 (t : ℕ) : ℤ :=
  ((bank11.getD (t / 128) []).getD (t / 16 % 8) []).getD (t % 16) 0

def fit11 (j : ℕ) : Prop :=
  ∀ i : Fin 32, cache11 (32*j+i.val) = quick (1024*11+(32*j+i.val))

instance (j) : Decidable (fit11 j) := by unfold fit11; infer_instance

private theorem row11_0 : fit11 0 := by decide +kernel
private theorem row11_1 : fit11 1 := by decide +kernel
private theorem row11_2 : fit11 2 := by decide +kernel
private theorem row11_3 : fit11 3 := by decide +kernel
private theorem row11_4 : fit11 4 := by decide +kernel
private theorem row11_5 : fit11 5 := by decide +kernel
private theorem row11_6 : fit11 6 := by decide +kernel
private theorem row11_7 : fit11 7 := by decide +kernel
private theorem row11_8 : fit11 8 := by decide +kernel
private theorem row11_9 : fit11 9 := by decide +kernel
private theorem row11_10 : fit11 10 := by decide +kernel
private theorem row11_11 : fit11 11 := by decide +kernel
private theorem row11_12 : fit11 12 := by decide +kernel
private theorem row11_13 : fit11 13 := by decide +kernel
private theorem row11_14 : fit11 14 := by decide +kernel
private theorem row11_15 : fit11 15 := by decide +kernel
private theorem row11_16 : fit11 16 := by decide +kernel
private theorem row11_17 : fit11 17 := by decide +kernel
private theorem row11_18 : fit11 18 := by decide +kernel
private theorem row11_19 : fit11 19 := by decide +kernel
private theorem row11_20 : fit11 20 := by decide +kernel
private theorem row11_21 : fit11 21 := by decide +kernel
private theorem row11_22 : fit11 22 := by decide +kernel
private theorem row11_23 : fit11 23 := by decide +kernel
private theorem row11_24 : fit11 24 := by decide +kernel
private theorem row11_25 : fit11 25 := by decide +kernel
private theorem row11_26 : fit11 26 := by decide +kernel
private theorem row11_27 : fit11 27 := by decide +kernel
private theorem row11_28 : fit11 28 := by decide +kernel
private theorem row11_29 : fit11 29 := by decide +kernel
private theorem row11_30 : fit11 30 := by decide +kernel
private theorem row11_31 : fit11 31 := by decide +kernel

theorem cached11 (t : ℕ) (ht : t < 1024) :
    cache11 t = code param416 (1024*11 + t) := by
  have chunks (j : Fin 32) : fit11 j.val := by
    fin_cases j
    · exact row11_0
    · exact row11_1
    · exact row11_2
    · exact row11_3
    · exact row11_4
    · exact row11_5
    · exact row11_6
    · exact row11_7
    · exact row11_8
    · exact row11_9
    · exact row11_10
    · exact row11_11
    · exact row11_12
    · exact row11_13
    · exact row11_14
    · exact row11_15
    · exact row11_16
    · exact row11_17
    · exact row11_18
    · exact row11_19
    · exact row11_20
    · exact row11_21
    · exact row11_22
    · exact row11_23
    · exact row11_24
    · exact row11_25
    · exact row11_26
    · exact row11_27
    · exact row11_28
    · exact row11_29
    · exact row11_30
    · exact row11_31
  have e := chunks ⟨t/32,by omega⟩ ⟨t%32,by omega⟩
  have eq : 32 * (t/32)+t%32 = t := by omega
  simpa only [eq,quick_eq] using e

end Sic4.Anchor.Measure

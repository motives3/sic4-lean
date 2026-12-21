import Sic4.AnchorMeasureFast

/-! A bank of integral query rows. The kernel checks the candidate
integers against the rational rows and their 416-bit parameter expansion. -/
namespace Sic4.Anchor.Measure
open Data
set_option Elab.async false
set_option exponentiation.threshold 800
set_option maxHeartbeats 100000000
set_option maxRecDepth 8192

private def bank4 : List (List (List ℤ)) := eval%
  ((List.range 8).map fun d => (List.range 8).map fun u =>
    (List.range 16).map fun j => quick (1024*4 + 128*d + 16*u + j))

def cache4 (t : ℕ) : ℤ :=
  ((bank4.getD (t / 128) []).getD (t / 16 % 8) []).getD (t % 16) 0

def fit4 (j : ℕ) : Prop :=
  ∀ i : Fin 32, cache4 (32*j+i.val) = quick (1024*4+(32*j+i.val))

instance (j) : Decidable (fit4 j) := by unfold fit4; infer_instance

private theorem row4_0 : fit4 0 := by decide +kernel
private theorem row4_1 : fit4 1 := by decide +kernel
private theorem row4_2 : fit4 2 := by decide +kernel
private theorem row4_3 : fit4 3 := by decide +kernel
private theorem row4_4 : fit4 4 := by decide +kernel
private theorem row4_5 : fit4 5 := by decide +kernel
private theorem row4_6 : fit4 6 := by decide +kernel
private theorem row4_7 : fit4 7 := by decide +kernel
private theorem row4_8 : fit4 8 := by decide +kernel
private theorem row4_9 : fit4 9 := by decide +kernel
private theorem row4_10 : fit4 10 := by decide +kernel
private theorem row4_11 : fit4 11 := by decide +kernel
private theorem row4_12 : fit4 12 := by decide +kernel
private theorem row4_13 : fit4 13 := by decide +kernel
private theorem row4_14 : fit4 14 := by decide +kernel
private theorem row4_15 : fit4 15 := by decide +kernel
private theorem row4_16 : fit4 16 := by decide +kernel
private theorem row4_17 : fit4 17 := by decide +kernel
private theorem row4_18 : fit4 18 := by decide +kernel
private theorem row4_19 : fit4 19 := by decide +kernel
private theorem row4_20 : fit4 20 := by decide +kernel
private theorem row4_21 : fit4 21 := by decide +kernel
private theorem row4_22 : fit4 22 := by decide +kernel
private theorem row4_23 : fit4 23 := by decide +kernel
private theorem row4_24 : fit4 24 := by decide +kernel
private theorem row4_25 : fit4 25 := by decide +kernel
private theorem row4_26 : fit4 26 := by decide +kernel
private theorem row4_27 : fit4 27 := by decide +kernel
private theorem row4_28 : fit4 28 := by decide +kernel
private theorem row4_29 : fit4 29 := by decide +kernel
private theorem row4_30 : fit4 30 := by decide +kernel
private theorem row4_31 : fit4 31 := by decide +kernel

theorem cached4 (t : ℕ) (ht : t < 1024) :
    cache4 t = code param416 (1024*4 + t) := by
  have chunks (j : Fin 32) : fit4 j.val := by
    fin_cases j
    · exact row4_0
    · exact row4_1
    · exact row4_2
    · exact row4_3
    · exact row4_4
    · exact row4_5
    · exact row4_6
    · exact row4_7
    · exact row4_8
    · exact row4_9
    · exact row4_10
    · exact row4_11
    · exact row4_12
    · exact row4_13
    · exact row4_14
    · exact row4_15
    · exact row4_16
    · exact row4_17
    · exact row4_18
    · exact row4_19
    · exact row4_20
    · exact row4_21
    · exact row4_22
    · exact row4_23
    · exact row4_24
    · exact row4_25
    · exact row4_26
    · exact row4_27
    · exact row4_28
    · exact row4_29
    · exact row4_30
    · exact row4_31
  have e := chunks ⟨t/32,by omega⟩ ⟨t%32,by omega⟩
  have eq : 32 * (t/32)+t%32 = t := by omega
  simpa only [eq,quick_eq] using e

end Sic4.Anchor.Measure

import Sic4.AnchorMeasureFast

/-! A bank of integral query rows. The kernel checks the candidate
integers against the rational rows and their 416-bit parameter expansion. -/
namespace Sic4.Anchor.Measure
open Data
set_option Elab.async false
set_option exponentiation.threshold 800
set_option maxHeartbeats 100000000
set_option maxRecDepth 8192

private def bank9 : List (List (List ℤ)) := eval%
  ((List.range 8).map fun d => (List.range 8).map fun u =>
    (List.range 16).map fun j => quick (1024*9 + 128*d + 16*u + j))

def cache9 (t : ℕ) : ℤ :=
  ((bank9.getD (t / 128) []).getD (t / 16 % 8) []).getD (t % 16) 0

def fit9 (j : ℕ) : Prop :=
  ∀ i : Fin 32, cache9 (32*j+i.val) = quick (1024*9+(32*j+i.val))

instance (j) : Decidable (fit9 j) := by unfold fit9; infer_instance

private theorem row9_0 : fit9 0 := by decide +kernel
private theorem row9_1 : fit9 1 := by decide +kernel
private theorem row9_2 : fit9 2 := by decide +kernel
private theorem row9_3 : fit9 3 := by decide +kernel
private theorem row9_4 : fit9 4 := by decide +kernel
private theorem row9_5 : fit9 5 := by decide +kernel
private theorem row9_6 : fit9 6 := by decide +kernel
private theorem row9_7 : fit9 7 := by decide +kernel
private theorem row9_8 : fit9 8 := by decide +kernel
private theorem row9_9 : fit9 9 := by decide +kernel
private theorem row9_10 : fit9 10 := by decide +kernel
private theorem row9_11 : fit9 11 := by decide +kernel
private theorem row9_12 : fit9 12 := by decide +kernel
private theorem row9_13 : fit9 13 := by decide +kernel
private theorem row9_14 : fit9 14 := by decide +kernel
private theorem row9_15 : fit9 15 := by decide +kernel
private theorem row9_16 : fit9 16 := by decide +kernel
private theorem row9_17 : fit9 17 := by decide +kernel
private theorem row9_18 : fit9 18 := by decide +kernel
private theorem row9_19 : fit9 19 := by decide +kernel
private theorem row9_20 : fit9 20 := by decide +kernel
private theorem row9_21 : fit9 21 := by decide +kernel
private theorem row9_22 : fit9 22 := by decide +kernel
private theorem row9_23 : fit9 23 := by decide +kernel
private theorem row9_24 : fit9 24 := by decide +kernel
private theorem row9_25 : fit9 25 := by decide +kernel
private theorem row9_26 : fit9 26 := by decide +kernel
private theorem row9_27 : fit9 27 := by decide +kernel
private theorem row9_28 : fit9 28 := by decide +kernel
private theorem row9_29 : fit9 29 := by decide +kernel
private theorem row9_30 : fit9 30 := by decide +kernel
private theorem row9_31 : fit9 31 := by decide +kernel

theorem cached9 (t : ℕ) (ht : t < 1024) :
    cache9 t = code param416 (1024*9 + t) := by
  have chunks (j : Fin 32) : fit9 j.val := by
    fin_cases j
    · exact row9_0
    · exact row9_1
    · exact row9_2
    · exact row9_3
    · exact row9_4
    · exact row9_5
    · exact row9_6
    · exact row9_7
    · exact row9_8
    · exact row9_9
    · exact row9_10
    · exact row9_11
    · exact row9_12
    · exact row9_13
    · exact row9_14
    · exact row9_15
    · exact row9_16
    · exact row9_17
    · exact row9_18
    · exact row9_19
    · exact row9_20
    · exact row9_21
    · exact row9_22
    · exact row9_23
    · exact row9_24
    · exact row9_25
    · exact row9_26
    · exact row9_27
    · exact row9_28
    · exact row9_29
    · exact row9_30
    · exact row9_31
  have e := chunks ⟨t/32,by omega⟩ ⟨t%32,by omega⟩
  have eq : 32 * (t/32)+t%32 = t := by omega
  simpa only [eq,quick_eq] using e

end Sic4.Anchor.Measure

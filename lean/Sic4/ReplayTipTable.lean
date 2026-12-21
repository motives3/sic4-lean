import Sic4.ReplayMinors
import Sic4.ReplayTipIndex
import Mathlib.Tactic.Eval

/-! The variable part of each determinant consists of five edges. Cache
the keys of these edges once per endpoint type, with their actual column
order checked against the enumeration used in the determinant identity. -/
namespace Sic4.Anchor.Replay.Patterns
open Records Slots Elim Graph
set_option Elab.async false
set_option maxHeartbeats 48000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

def dim (t : Fin 18) : ℕ := descriptor t.val % 4 % 3 + 5

instance (t : Fin 18) : NeZero (dim t) := ⟨by unfold dim; omega⟩

theorem limit (t : Fin 18) : dim t ≤ 7 := by unfold dim; omega

def ends (t : Fin 18) (e : ℕ) (j : Fin 5) : Fin (dim t) :=
  Fin.ofNat (dim t) ((descriptor t.val >>> (e + 3*j.val)) % 8)

def tip (t : Fin 18) (p : Fin 120) := columnMinor (ends t 2) (ends t 17) (order5 p)

def direct (t : Fin 18) (p : Fin 120) :=
  code (pad (limit t) (tip t p))

private def keys : List (List (List ℕ)) := eval%
  List.ofFn fun t => (List.range 10).map fun i =>
    (List.range 12).map fun j => direct t ⟨(12*i+j)%120,by omega⟩

def cache (t : Fin 18) (p : Fin 120) :=
  (((keys.getD t.val []).getD (p.val/12) []).getD (p.val%12) 0)

def checked (t : Fin 18) := ∀ p : Fin 120, cache t p = direct t p
instance (t) : Decidable (checked t) := by unfold checked; infer_instance

private theorem check0 : checked 0 := by decide +kernel
private theorem check1 : checked 1 := by decide +kernel
private theorem check2 : checked 2 := by decide +kernel
private theorem check3 : checked 3 := by decide +kernel
private theorem check4 : checked 4 := by decide +kernel
private theorem check5 : checked 5 := by decide +kernel
private theorem check6 : checked 6 := by decide +kernel
private theorem check7 : checked 7 := by decide +kernel
private theorem check8 : checked 8 := by decide +kernel
private theorem check9 : checked 9 := by decide +kernel
private theorem check10 : checked 10 := by decide +kernel
private theorem check11 : checked 11 := by decide +kernel
private theorem check12 : checked 12 := by decide +kernel
private theorem check13 : checked 13 := by decide +kernel
private theorem check14 : checked 14 := by decide +kernel
private theorem check15 : checked 15 := by decide +kernel
private theorem check16 : checked 16 := by decide +kernel
private theorem check17 : checked 17 := by decide +kernel

theorem cache_ok (t : Fin 18) : checked t := by
  fin_cases t
  · exact check0
  · exact check1
  · exact check2
  · exact check3
  · exact check4
  · exact check5
  · exact check6
  · exact check7
  · exact check8
  · exact check9
  · exact check10
  · exact check11
  · exact check12
  · exact check13
  · exact check14
  · exact check15
  · exact check16
  · exact check17

end Sic4.Anchor.Replay.Patterns

import Sic4.AnchorDiagDigitsData
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-! # Kernel checks for the packed square sums -/

namespace Sic4.Anchor.DiagDigits
open Finset

set_option maxHeartbeats 30000000
set_option maxRecDepth 8192
set_option Elab.async false

def ssq (bias : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, x =>
    let u := x % 2^96
    let v := u - bias + (bias - u)
    v*v + ssq bias n (x >>> 96)

def checks (i : Fin 637) : Prop :=
  aRow i < 2^(96*539) ∧ ssq (2^40) 539 (aRow i) ≤ 2^64 ∧
  ssq (2^40) 539 (bCol i) ≤ 165^2 * 2^64

instance (i : Fin 637) : Decidable (checks i) := by unfold checks; infer_instance


private def window (g : Fin 40) : Prop :=
  ∀ j : Fin 16, if h : 16 * g.val + j.val < 637 then checks ⟨_,h⟩ else True
private instance (g : Fin 40) : Decidable (window g) := by unfold window; infer_instance

private theorem block0 : window 0 := by decide +kernel
private theorem block1 : window 1 := by decide +kernel
private theorem block2 : window 2 := by decide +kernel
private theorem block3 : window 3 := by decide +kernel
private theorem block4 : window 4 := by decide +kernel
private theorem block5 : window 5 := by decide +kernel
private theorem block6 : window 6 := by decide +kernel
private theorem block7 : window 7 := by decide +kernel
private theorem block8 : window 8 := by decide +kernel
private theorem block9 : window 9 := by decide +kernel
private theorem block10 : window 10 := by decide +kernel
private theorem block11 : window 11 := by decide +kernel
private theorem block12 : window 12 := by decide +kernel
private theorem block13 : window 13 := by decide +kernel
private theorem block14 : window 14 := by decide +kernel
private theorem block15 : window 15 := by decide +kernel
private theorem block16 : window 16 := by decide +kernel
private theorem block17 : window 17 := by decide +kernel
private theorem block18 : window 18 := by decide +kernel
private theorem block19 : window 19 := by decide +kernel
private theorem block20 : window 20 := by decide +kernel
private theorem block21 : window 21 := by decide +kernel
private theorem block22 : window 22 := by decide +kernel
private theorem block23 : window 23 := by decide +kernel
private theorem block24 : window 24 := by decide +kernel
private theorem block25 : window 25 := by decide +kernel
private theorem block26 : window 26 := by decide +kernel
private theorem block27 : window 27 := by decide +kernel
private theorem block28 : window 28 := by decide +kernel
private theorem block29 : window 29 := by decide +kernel
private theorem block30 : window 30 := by decide +kernel
private theorem block31 : window 31 := by decide +kernel
private theorem block32 : window 32 := by decide +kernel
private theorem block33 : window 33 := by decide +kernel
private theorem block34 : window 34 := by decide +kernel
private theorem block35 : window 35 := by decide +kernel
private theorem block36 : window 36 := by decide +kernel
private theorem block37 : window 37 := by decide +kernel
private theorem block38 : window 38 := by decide +kernel
private theorem block39 : window 39 := by decide +kernel

private theorem blocks (g : Fin 40) : window g := by
  fin_cases g
  · exact block0
  · exact block1
  · exact block2
  · exact block3
  · exact block4
  · exact block5
  · exact block6
  · exact block7
  · exact block8
  · exact block9
  · exact block10
  · exact block11
  · exact block12
  · exact block13
  · exact block14
  · exact block15
  · exact block16
  · exact block17
  · exact block18
  · exact block19
  · exact block20
  · exact block21
  · exact block22
  · exact block23
  · exact block24
  · exact block25
  · exact block26
  · exact block27
  · exact block28
  · exact block29
  · exact block30
  · exact block31
  · exact block32
  · exact block33
  · exact block34
  · exact block35
  · exact block36
  · exact block37
  · exact block38
  · exact block39

theorem checks_all (i : Fin 637) : checks i := by
  have h := blocks ⟨i.val / 16, by omega⟩ ⟨i.val % 16, by omega⟩
  have eq : 16 * (i.val / 16) + i.val % 16 = i.val := Nat.div_add_mod _ _
  simpa only [eq, dif_pos i.isLt] using h

end Sic4.Anchor.DiagDigits

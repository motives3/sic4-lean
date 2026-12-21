import Sic4.AnchorSegments
import Sic4.AnchorExpand
import Mathlib.Tactic.Eval

/-! The two large factors for each parameter row are checked against
the original digits. The cached pair can then be reused in each dot product. -/
namespace Sic4.Anchor.Data
open Columns
set_option Elab.async false
set_option exponentiation.threshold 800
set_option maxHeartbeats 100000000
set_option maxRecDepth 8192

def pairAt (i : Fin 539) : ℤ × ℤ :=
  (expandLeft 539 (changeRows i), expandRight 539 (changeRows i))

private def pairs : List (List (ℤ × ℤ)) := eval%
  ((List.range 17).map fun i => (List.range 32).map fun j =>
    if h : 32*i+j < 539 then pairAt ⟨32*i+j,h⟩ else (0,0))

def factors (i : Fin 539) : ℤ × ℤ :=
  (pairs.getD (i.val / 32) []).getD (i.val % 32) (0,0)

private def Fits (i : Fin 539) : Prop := factors i = pairAt i
private instance (i) : Decidable (Fits i) := by unfold Fits; infer_instance

private theorem fit0 : part Fits 0 := by decide +kernel
private theorem fit1 : part Fits 1 := by decide +kernel
private theorem fit2 : part Fits 2 := by decide +kernel
private theorem fit3 : part Fits 3 := by decide +kernel
private theorem fit4 : part Fits 4 := by decide +kernel
private theorem fit5 : part Fits 5 := by decide +kernel
private theorem fit6 : part Fits 6 := by decide +kernel
private theorem fit7 : part Fits 7 := by decide +kernel
private theorem fit8 : part Fits 8 := by decide +kernel
private theorem fit9 : part Fits 9 := by decide +kernel
private theorem fit10 : part Fits 10 := by decide +kernel
private theorem fit11 : part Fits 11 := by decide +kernel
private theorem fit12 : part Fits 12 := by decide +kernel
private theorem fit13 : part Fits 13 := by decide +kernel
private theorem fit14 : part Fits 14 := by decide +kernel
private theorem fit15 : part Fits 15 := by decide +kernel
private theorem fit16 : part Fits 16 := by decide +kernel
private theorem fit17 : part Fits 17 := by decide +kernel
private theorem fit18 : part Fits 18 := by decide +kernel
private theorem fit19 : part Fits 19 := by decide +kernel
private theorem fit20 : part Fits 20 := by decide +kernel
private theorem fit21 : part Fits 21 := by decide +kernel
private theorem fit22 : part Fits 22 := by decide +kernel
private theorem fit23 : part Fits 23 := by decide +kernel
private theorem fit24 : part Fits 24 := by decide +kernel
private theorem fit25 : part Fits 25 := by decide +kernel
private theorem fit26 : part Fits 26 := by decide +kernel
private theorem fit27 : part Fits 27 := by decide +kernel
private theorem fit28 : part Fits 28 := by decide +kernel
private theorem fit29 : part Fits 29 := by decide +kernel
private theorem fit30 : part Fits 30 := by decide +kernel
private theorem fit31 : part Fits 31 := by decide +kernel
private theorem fit32 : part Fits 32 := by decide +kernel
private theorem fit33 : part Fits 33 := by decide +kernel
private theorem fit34 : part Fits 34 := by decide +kernel
private theorem fit35 : part Fits 35 := by decide +kernel
private theorem fit36 : part Fits 36 := by decide +kernel
private theorem fit37 : part Fits 37 := by decide +kernel
private theorem fit38 : part Fits 38 := by decide +kernel
private theorem fit39 : part Fits 39 := by decide +kernel
private theorem fit40 : part Fits 40 := by decide +kernel
private theorem fit41 : part Fits 41 := by decide +kernel
private theorem fit42 : part Fits 42 := by decide +kernel
private theorem fit43 : part Fits 43 := by decide +kernel
private theorem fit44 : part Fits 44 := by decide +kernel
private theorem fit45 : part Fits 45 := by decide +kernel
private theorem fit46 : part Fits 46 := by decide +kernel
private theorem fit47 : part Fits 47 := by decide +kernel
private theorem fit48 : part Fits 48 := by decide +kernel
private theorem fit49 : part Fits 49 := by decide +kernel
private theorem fit50 : part Fits 50 := by decide +kernel
private theorem fit51 : part Fits 51 := by decide +kernel
private theorem fit52 : part Fits 52 := by decide +kernel
private theorem fit53 : part Fits 53 := by decide +kernel
private theorem fit54 : part Fits 54 := by decide +kernel
private theorem fit55 : part Fits 55 := by decide +kernel
private theorem fit56 : part Fits 56 := by decide +kernel
private theorem fit57 : part Fits 57 := by decide +kernel
private theorem fit58 : part Fits 58 := by decide +kernel
private theorem fit59 : part Fits 59 := by decide +kernel
private theorem fit60 : part Fits 60 := by decide +kernel
private theorem fit61 : part Fits 61 := by decide +kernel
private theorem fit62 : part Fits 62 := by decide +kernel
private theorem fit63 : part Fits 63 := by decide +kernel
private theorem fit64 : part Fits 64 := by decide +kernel
private theorem fit65 : part Fits 65 := by decide +kernel
private theorem fit66 : part Fits 66 := by decide +kernel
private theorem fit67 : part Fits 67 := by decide +kernel

theorem factors_ok (i : Fin 539) : factors i = pairAt i := by
  refine all_parts Fits ?_ i
  intro j
  fin_cases j
  · exact fit0
  · exact fit1
  · exact fit2
  · exact fit3
  · exact fit4
  · exact fit5
  · exact fit6
  · exact fit7
  · exact fit8
  · exact fit9
  · exact fit10
  · exact fit11
  · exact fit12
  · exact fit13
  · exact fit14
  · exact fit15
  · exact fit16
  · exact fit17
  · exact fit18
  · exact fit19
  · exact fit20
  · exact fit21
  · exact fit22
  · exact fit23
  · exact fit24
  · exact fit25
  · exact fit26
  · exact fit27
  · exact fit28
  · exact fit29
  · exact fit30
  · exact fit31
  · exact fit32
  · exact fit33
  · exact fit34
  · exact fit35
  · exact fit36
  · exact fit37
  · exact fit38
  · exact fit39
  · exact fit40
  · exact fit41
  · exact fit42
  · exact fit43
  · exact fit44
  · exact fit45
  · exact fit46
  · exact fit47
  · exact fit48
  · exact fit49
  · exact fit50
  · exact fit51
  · exact fit52
  · exact fit53
  · exact fit54
  · exact fit55
  · exact fit56
  · exact fit57
  · exact fit58
  · exact fit59
  · exact fit60
  · exact fit61
  · exact fit62
  · exact fit63
  · exact fit64
  · exact fit65
  · exact fit66
  · exact fit67

def normDigits := square (fun i => (factors i).1) (fun i => (factors i).2)

theorem normDigits_ok (k : ℕ) :
    normDigits k = ∑ a, (decode k |>.dot parameter a)^2 :=
  norm_by_digits _ _ (fun i => congrArg Prod.fst (factors_ok i))
    (fun i => congrArg Prod.snd (factors_ok i)) k

end Sic4.Anchor.Data

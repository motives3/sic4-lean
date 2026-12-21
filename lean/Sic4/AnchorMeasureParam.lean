import Sic4.AnchorMeasureDigits
import Sic4.AnchorSegments

/-! # Exact verification of the signed 416-bit parameter cache

Each group checks at most eight rows against the expansion of the
original input. The final group checks the remaining three rows.
-/

namespace Sic4.Anchor.Data

open Columns
set_option Elab.async false
set_option exponentiation.threshold 800
set_option maxHeartbeats 100000000
set_option maxRecDepth 8192

private def agrees (i : Fin 539) : Prop := param416 i = source416 i

private instance (i) : Decidable (agrees i) := by unfold agrees; infer_instance

private theorem block0 : part agrees 0 := by decide +kernel
private theorem block1 : part agrees 1 := by decide +kernel
private theorem block2 : part agrees 2 := by decide +kernel
private theorem block3 : part agrees 3 := by decide +kernel
private theorem block4 : part agrees 4 := by decide +kernel
private theorem block5 : part agrees 5 := by decide +kernel
private theorem block6 : part agrees 6 := by decide +kernel
private theorem block7 : part agrees 7 := by decide +kernel
private theorem block8 : part agrees 8 := by decide +kernel
private theorem block9 : part agrees 9 := by decide +kernel
private theorem block10 : part agrees 10 := by decide +kernel
private theorem block11 : part agrees 11 := by decide +kernel
private theorem block12 : part agrees 12 := by decide +kernel
private theorem block13 : part agrees 13 := by decide +kernel
private theorem block14 : part agrees 14 := by decide +kernel
private theorem block15 : part agrees 15 := by decide +kernel
private theorem block16 : part agrees 16 := by decide +kernel
private theorem block17 : part agrees 17 := by decide +kernel
private theorem block18 : part agrees 18 := by decide +kernel
private theorem block19 : part agrees 19 := by decide +kernel
private theorem block20 : part agrees 20 := by decide +kernel
private theorem block21 : part agrees 21 := by decide +kernel
private theorem block22 : part agrees 22 := by decide +kernel
private theorem block23 : part agrees 23 := by decide +kernel
private theorem block24 : part agrees 24 := by decide +kernel
private theorem block25 : part agrees 25 := by decide +kernel
private theorem block26 : part agrees 26 := by decide +kernel
private theorem block27 : part agrees 27 := by decide +kernel
private theorem block28 : part agrees 28 := by decide +kernel
private theorem block29 : part agrees 29 := by decide +kernel
private theorem block30 : part agrees 30 := by decide +kernel
private theorem block31 : part agrees 31 := by decide +kernel
private theorem block32 : part agrees 32 := by decide +kernel
private theorem block33 : part agrees 33 := by decide +kernel
private theorem block34 : part agrees 34 := by decide +kernel
private theorem block35 : part agrees 35 := by decide +kernel
private theorem block36 : part agrees 36 := by decide +kernel
private theorem block37 : part agrees 37 := by decide +kernel
private theorem block38 : part agrees 38 := by decide +kernel
private theorem block39 : part agrees 39 := by decide +kernel
private theorem block40 : part agrees 40 := by decide +kernel
private theorem block41 : part agrees 41 := by decide +kernel
private theorem block42 : part agrees 42 := by decide +kernel
private theorem block43 : part agrees 43 := by decide +kernel
private theorem block44 : part agrees 44 := by decide +kernel
private theorem block45 : part agrees 45 := by decide +kernel
private theorem block46 : part agrees 46 := by decide +kernel
private theorem block47 : part agrees 47 := by decide +kernel
private theorem block48 : part agrees 48 := by decide +kernel
private theorem block49 : part agrees 49 := by decide +kernel
private theorem block50 : part agrees 50 := by decide +kernel
private theorem block51 : part agrees 51 := by decide +kernel
private theorem block52 : part agrees 52 := by decide +kernel
private theorem block53 : part agrees 53 := by decide +kernel
private theorem block54 : part agrees 54 := by decide +kernel
private theorem block55 : part agrees 55 := by decide +kernel
private theorem block56 : part agrees 56 := by decide +kernel
private theorem block57 : part agrees 57 := by decide +kernel
private theorem block58 : part agrees 58 := by decide +kernel
private theorem block59 : part agrees 59 := by decide +kernel
private theorem block60 : part agrees 60 := by decide +kernel
private theorem block61 : part agrees 61 := by decide +kernel
private theorem block62 : part agrees 62 := by decide +kernel
private theorem block63 : part agrees 63 := by decide +kernel
private theorem block64 : part agrees 64 := by decide +kernel
private theorem block65 : part agrees 65 := by decide +kernel
private theorem block66 : part agrees 66 := by decide +kernel
private theorem block67 : part agrees 67 := by decide +kernel

private theorem all_agree (i : Fin 539) : agrees i := by
  refine all_parts agrees ?_ i
  intro j
  fin_cases j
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
  · exact block40
  · exact block41
  · exact block42
  · exact block43
  · exact block44
  · exact block45
  · exact block46
  · exact block47
  · exact block48
  · exact block49
  · exact block50
  · exact block51
  · exact block52
  · exact block53
  · exact block54
  · exact block55
  · exact block56
  · exact block57
  · exact block58
  · exact block59
  · exact block60
  · exact block61
  · exact block62
  · exact block63
  · exact block64
  · exact block65
  · exact block66
  · exact block67

theorem param416_ok (i : Fin 539) : param416 i = Columns.join (parameter i) :=
  Eq.trans (all_agree i) (source416_ok i)

end Sic4.Anchor.Data

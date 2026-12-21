import Sic4.AnchorRawTable0
import Sic4.AnchorRawTable1
import Sic4.AnchorRawTable2
import Sic4.AnchorRawTable3
import Sic4.AnchorRawTable4
import Sic4.AnchorRawTable5
import Sic4.AnchorRawTable6
import Sic4.AnchorRawTable7
import Sic4.AnchorRawTable8
import Sic4.AnchorRawTable9
import Sic4.AnchorRawTable10
import Sic4.AnchorRawTable11

/-! The twelve charged integer tables use a common denominator of 4^11. -/
noncomputable section
namespace Sic4.Anchor.Data
open Link.WalshCheck Correction

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
set_option Elab.async false

def rawTable (b : Fin 12) : Matrix (Fin (size b)) BasisLabels C :=
  match b with
  | 0 => rawTable0
  | 1 => rawTable1
  | 2 => rawTable2
  | 3 => rawTable3
  | 4 => rawTable4
  | 5 => rawTable5
  | 6 => rawTable6
  | 7 => rawTable7
  | 8 => rawTable8
  | 9 => rawTable9
  | 10 => rawTable10
  | 11 => rawTable11

theorem rawTable_ok (b : Fin 12) :
    ∀ i j, evalC (rawTable b i j) = 4^11 * reference b i j := by
  fin_cases b
  · exact rawTable0_ok
  · exact rawTable1_ok
  · exact rawTable2_ok
  · exact rawTable3_ok
  · exact rawTable4_ok
  · exact rawTable5_ok
  · exact rawTable6_ok
  · exact rawTable7_ok
  · exact rawTable8_ok
  · exact rawTable9_ok
  · exact rawTable10_ok
  · exact rawTable11_ok

theorem rawTable_packed (b : Fin 12) (i : Fin (size b)) :
    ∃ z, ∀ j, rawTable b i j = decodeRow z j := by
  fin_cases b <;> exact ⟨_, fun _ => rfl⟩

end Sic4.Anchor.Data

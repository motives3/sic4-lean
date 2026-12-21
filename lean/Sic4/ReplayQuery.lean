import Sic4.ReplayQuerySound
import Sic4.ReplayQueryBlock0
import Sic4.ReplayQueryBlock1
import Sic4.ReplayQueryBlock2
import Sic4.ReplayQueryBlock3
import Sic4.ReplayQueryBlock4
import Sic4.ReplayQueryBlock5
import Sic4.ReplayQueryBlock6
import Sic4.ReplayQueryBlock7
import Sic4.ReplayQueryBlock8
import Sic4.ReplayQueryBlock9
import Sic4.ReplayQueryBlock10
import Sic4.ReplayQueryBlock11

/-! # Identification of all twelve Gram tables

Each entry is the real graph moment of its stored representative,
with only the three anchor labels required to be distinct. In
particular, the reduction uses the same lookup index as the rational
coefficient rows.
-/
namespace Sic4.Anchor.Replay.Queries

set_option Elab.async false
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192

theorem checked (b : Fin 12) : ∀ i, rowOK b i := by
  fin_cases b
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

theorem request_lt (b : Fin 12) (i j : Fin (Data.size b)) : Data.request b i j < 11792 :=
  (row_sound standard i j (checked b)).1

theorem identity (S : SIC) (b : Fin 12) (i j : Fin (Data.size b)) :
    (realGram (Data.tables S b) - realGram (Data.tables standard b)) i j =
      (Real.sqrt 5)^((canonical (Data.request b i j)).length % 2) *
        Graph.deltaDistinct S (canonical (Data.request b i j)) :=
  (row_sound S i j (checked b)).2

end Sic4.Anchor.Replay.Queries

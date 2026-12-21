import Sic4.ReplayRecordsN0
import Sic4.ReplayRecordsN1
import Sic4.ReplayRecordsN2
import Sic4.ReplayRecordsN3
import Sic4.ReplayRecordsN4
import Sic4.ReplayRecordsN5
import Sic4.ReplayRecordsN6
import Sic4.ReplayRecordsN7
import Sic4.ReplayRecordsN8
import Sic4.ReplayRecordsN9
import Sic4.ReplayRecordsN10
import Sic4.ReplayRecordsN11
import Sic4.ReplayRecordsN12
import Sic4.ReplayRecordsN13
import Sic4.ReplayRecordsN14
import Sic4.ReplayRecordsN15
import Sic4.ReplayRecordsN16
import Sic4.ReplayRecordsRows
import Sic4.ReplayRecordsDict
import Sic4.AnchorErrorsOrder

/-! Quotient graph records. Node, sparse row and dictionary references
are one-based. A node has 24 six-bit arcs, a length and hole byte, an
opcode, two bytes of parameters, a row number and two five-byte links. -/
namespace Sic4.Anchor.Replay.Records

def nodes (i : ℕ) : ℕ :=
  let j := i - 1
  match j / 65536 with
  | 0 => nodeGroup0 (j % 65536)
  | 1 => nodeGroup1 (j % 65536)
  | 2 => nodeGroup2 (j % 65536)
  | 3 => nodeGroup3 (j % 65536)
  | 4 => nodeGroup4 (j % 65536)
  | 5 => nodeGroup5 (j % 65536)
  | 6 => nodeGroup6 (j % 65536)
  | 7 => nodeGroup7 (j % 65536)
  | 8 => nodeGroup8 (j % 65536)
  | 9 => nodeGroup9 (j % 65536)
  | 10 => nodeGroup10 (j % 65536)
  | 11 => nodeGroup11 (j % 65536)
  | 12 => nodeGroup12 (j % 65536)
  | 13 => nodeGroup13 (j % 65536)
  | 14 => nodeGroup14 (j % 65536)
  | 15 => nodeGroup15 (j % 65536)
  | 16 => nodeGroup16 (j % 65536)
  | _ => 0

def rows := rowGroup

def dict (i : ℕ) : Elim.Stored :=
  let w := dictGroup i
  ⟨w % 8 % 7 + 1, Elim.arcs _ (w >>> 8) ((w >>> 3) % 32)⟩

theorem dict_size (i : ℕ) : (dict i).size ≤ 7 := by
  simp only [dict]
  omega

end Sic4.Anchor.Replay.Records

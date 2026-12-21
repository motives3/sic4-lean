import Sic4.ReplaySpan
import Sic4.ReplayGraphPrefix1
import Sic4.ReplayGraphChunk1062
import Sic4.ReplayQuerySlice96
import Sic4.ReplayQuerySlice352
import Sic4.ReplayQuerySlice608
import Sic4.ReplayQuerySlice864
import Sic4.ReplayQuerySlice1120
import Sic4.ReplayQuerySlice1376
import Sic4.ReplayLinear
import Sic4.ReplayQuery

/-!
# Finite checks for the fixed tables

Graph nodes are numbered from one, determinant slots and requests from
zero. These bounds count the shared records once, irrespective of how
many matrix entries use them. The diagonal tests apply only to the
reference array.
-/
namespace Sic4.Anchor.Replay
set_option Elab.async false
set_option maxHeartbeats 3500000
set_option maxRecDepth 8192

structure Pending : Prop where
  nodes : GraphTrace.Range GraphTrace.fixed 3392 1086464
  minors : Linear.Holds Roots.checkMinor 6 8194
  queries : Linear.Holds Roots.checkQuery 1632 11792
  columns : Measure.Remaining

theorem Pending.checks (p : Pending) : Checks where
  graph := (GraphTrace.ready3392.append p.nodes).append GraphTrace.page1062
  determinants := p.minors
  requests := (Roots.rangeQuery96.concat (Roots.rangeQuery352.concat
    (Roots.rangeQuery608.concat Roots.rangeQuery864))).concat
      ((Roots.rangeQuery1120.concat Roots.rangeQuery1376).concat p.queries)
  locations := Queries.checked
  elimination := Linear.checkedBank
  readout := Linear.checkedQueries

theorem Pending.standard (p : Pending) (S : SIC) : S.IsStandard :=
  p.checks.classify p.columns S

end Sic4.Anchor.Replay

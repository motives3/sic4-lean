import Sic4.ReplayLinearQueries0
import Sic4.ReplayLinearQueries1
import Sic4.ReplayLinearQueries2
import Sic4.ReplayLinearQueries3

namespace Sic4.Anchor.Replay.Linear

theorem checkedQueries : Holds finalTest 0 11792 :=
  (Holds.concat (Holds.concat Queries0 Queries1) (Holds.concat Queries2 Queries3))

end Sic4.Anchor.Replay.Linear

import Sic4.ReplayLinearPass0
import Sic4.ReplayLinearPass1
import Sic4.ReplayLinearPass2
import Sic4.ReplayLinearPass3
import Sic4.ReplayLinearPass4
import Sic4.ReplayLinearPass5
import Sic4.ReplayLinearPass6
import Sic4.ReplayLinearPass7
import Sic4.ReplayLinearPass8
import Sic4.ReplayLinearPass9
import Sic4.ReplayLinearPass10
import Sic4.ReplayLinearPass11
import Sic4.ReplayLinearPass12
import Sic4.ReplayLinearPass13
import Sic4.ReplayLinearPass14
import Sic4.ReplayLinearPass15

namespace Sic4.Anchor.Replay.Linear

theorem checkedBank : Holds test 0 17937 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat Pass0 Pass1) (Holds.concat Pass2 Pass3)) (Holds.concat (Holds.concat Pass4 Pass5) (Holds.concat Pass6 Pass7))) (Holds.concat (Holds.concat (Holds.concat Pass8 Pass9) (Holds.concat Pass10 Pass11)) (Holds.concat (Holds.concat Pass12 Pass13) (Holds.concat Pass14 Pass15))))

end Sic4.Anchor.Replay.Linear

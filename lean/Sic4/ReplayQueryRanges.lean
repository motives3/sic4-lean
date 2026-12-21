import Sic4.ReplayQuerySlice96
import Sic4.ReplayQuerySlice352
import Sic4.ReplayQuerySlice608
import Sic4.ReplayQuerySlice864
import Sic4.ReplayQuerySlice1120
import Sic4.ReplayQuerySlice1376
import Sic4.ReplayQuerySlice1632
import Sic4.ReplayQuerySlice1888
import Sic4.ReplayQuerySlice2144
import Sic4.ReplayQuerySlice2400
import Sic4.ReplayQuerySlice2656
import Sic4.ReplayQuerySlice2912
import Sic4.ReplayQuerySlice3168
import Sic4.ReplayQuerySlice3424
import Sic4.ReplayQuerySlice3680
import Sic4.ReplayQuerySlice3936
import Sic4.ReplayQuerySlice4192
import Sic4.ReplayQuerySlice4448
import Sic4.ReplayQuerySlice4704
import Sic4.ReplayQuerySlice4960
import Sic4.ReplayQuerySlice5216
import Sic4.ReplayQuerySlice5472
import Sic4.ReplayQuerySlice5728
import Sic4.ReplayQuerySlice5984
import Sic4.ReplayQuerySlice6240
import Sic4.ReplayQuerySlice6496
import Sic4.ReplayQuerySlice6752
import Sic4.ReplayQuerySlice7008
import Sic4.ReplayQuerySlice7264
import Sic4.ReplayQuerySlice7520
import Sic4.ReplayQuerySlice7776
import Sic4.ReplayQuerySlice8032
import Sic4.ReplayQuerySlice8288
import Sic4.ReplayQuerySlice8544
import Sic4.ReplayQuerySlice8800
import Sic4.ReplayQuerySlice9056
import Sic4.ReplayQuerySlice9312
import Sic4.ReplayQuerySlice9568
import Sic4.ReplayQuerySlice9824
import Sic4.ReplayQuerySlice10080
import Sic4.ReplayQuerySlice10336
import Sic4.ReplayQuerySlice10592
import Sic4.ReplayQuerySlice10848
import Sic4.ReplayQuerySlice11104
import Sic4.ReplayQuerySlice11360
import Sic4.ReplayQuerySlice11616

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

theorem checkedQuery : Holds checkQuery 96 11792 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat (Holds.concat rangeQuery96 rangeQuery352) (Holds.concat rangeQuery608 (Holds.concat rangeQuery864 rangeQuery1120))) (Holds.concat (Holds.concat rangeQuery1376 (Holds.concat rangeQuery1632 rangeQuery1888)) (Holds.concat rangeQuery2144 (Holds.concat rangeQuery2400 rangeQuery2656)))) (Holds.concat (Holds.concat (Holds.concat rangeQuery2912 (Holds.concat rangeQuery3168 rangeQuery3424)) (Holds.concat rangeQuery3680 (Holds.concat rangeQuery3936 rangeQuery4192))) (Holds.concat (Holds.concat rangeQuery4448 (Holds.concat rangeQuery4704 rangeQuery4960)) (Holds.concat rangeQuery5216 (Holds.concat rangeQuery5472 rangeQuery5728))))) (Holds.concat (Holds.concat (Holds.concat (Holds.concat rangeQuery5984 rangeQuery6240) (Holds.concat rangeQuery6496 (Holds.concat rangeQuery6752 rangeQuery7008))) (Holds.concat (Holds.concat rangeQuery7264 (Holds.concat rangeQuery7520 rangeQuery7776)) (Holds.concat rangeQuery8032 (Holds.concat rangeQuery8288 rangeQuery8544)))) (Holds.concat (Holds.concat (Holds.concat rangeQuery8800 (Holds.concat rangeQuery9056 rangeQuery9312)) (Holds.concat rangeQuery9568 (Holds.concat rangeQuery9824 rangeQuery10080))) (Holds.concat (Holds.concat rangeQuery10336 (Holds.concat rangeQuery10592 rangeQuery10848)) (Holds.concat rangeQuery11104 (Holds.concat rangeQuery11360 rangeQuery11616))))))

end Sic4.Anchor.Replay.Roots

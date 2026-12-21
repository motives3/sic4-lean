import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionQuery1120 : Holds checkQuery 1120 1136 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery1136 : Holds checkQuery 1136 1152 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery1152 : Holds checkQuery 1152 1168 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery1168 : Holds checkQuery 1168 1184 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery1184 : Holds checkQuery 1184 1200 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery1200 : Holds checkQuery 1200 1216 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery1216 : Holds checkQuery 1216 1232 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery1232 : Holds checkQuery 1232 1248 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery1248 : Holds checkQuery 1248 1264 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery1264 : Holds checkQuery 1264 1280 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery1280 : Holds checkQuery 1280 1296 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery1296 : Holds checkQuery 1296 1312 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery1312 : Holds checkQuery 1312 1328 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery1328 : Holds checkQuery 1328 1344 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery1344 : Holds checkQuery 1344 1360 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery1360 : Holds checkQuery 1360 1376 :=
  Span.holds (by decide +kernel)

theorem rangeQuery1120 : Holds checkQuery 1120 1376 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionQuery1120 sectionQuery1136) (Holds.concat sectionQuery1152 sectionQuery1168)) (Holds.concat (Holds.concat sectionQuery1184 sectionQuery1200) (Holds.concat sectionQuery1216 sectionQuery1232))) (Holds.concat (Holds.concat (Holds.concat sectionQuery1248 sectionQuery1264) (Holds.concat sectionQuery1280 sectionQuery1296)) (Holds.concat (Holds.concat sectionQuery1312 sectionQuery1328) (Holds.concat sectionQuery1344 sectionQuery1360))))

end Sic4.Anchor.Replay.Roots

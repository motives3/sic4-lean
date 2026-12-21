import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor1286 : Holds checkMinor 1286 1288 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1288 : Holds checkMinor 1288 1290 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1290 : Holds checkMinor 1290 1292 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1292 : Holds checkMinor 1292 1294 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1294 : Holds checkMinor 1294 1296 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1296 : Holds checkMinor 1296 1298 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1298 : Holds checkMinor 1298 1300 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1300 : Holds checkMinor 1300 1302 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1302 : Holds checkMinor 1302 1304 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1304 : Holds checkMinor 1304 1306 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1306 : Holds checkMinor 1306 1308 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1308 : Holds checkMinor 1308 1310 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1310 : Holds checkMinor 1310 1312 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1312 : Holds checkMinor 1312 1314 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1314 : Holds checkMinor 1314 1316 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1316 : Holds checkMinor 1316 1318 :=
  Span.holds (by decide +kernel)

theorem rangeMinor1286 : Holds checkMinor 1286 1318 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor1286 sectionMinor1288) (Holds.concat sectionMinor1290 sectionMinor1292)) (Holds.concat (Holds.concat sectionMinor1294 sectionMinor1296) (Holds.concat sectionMinor1298 sectionMinor1300))) (Holds.concat (Holds.concat (Holds.concat sectionMinor1302 sectionMinor1304) (Holds.concat sectionMinor1306 sectionMinor1308)) (Holds.concat (Holds.concat sectionMinor1310 sectionMinor1312) (Holds.concat sectionMinor1314 sectionMinor1316))))

end Sic4.Anchor.Replay.Roots

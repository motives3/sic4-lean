import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor1254 : Holds checkMinor 1254 1256 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1256 : Holds checkMinor 1256 1258 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1258 : Holds checkMinor 1258 1260 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1260 : Holds checkMinor 1260 1262 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1262 : Holds checkMinor 1262 1264 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1264 : Holds checkMinor 1264 1266 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1266 : Holds checkMinor 1266 1268 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1268 : Holds checkMinor 1268 1270 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1270 : Holds checkMinor 1270 1272 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1272 : Holds checkMinor 1272 1274 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1274 : Holds checkMinor 1274 1276 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1276 : Holds checkMinor 1276 1278 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1278 : Holds checkMinor 1278 1280 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1280 : Holds checkMinor 1280 1282 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1282 : Holds checkMinor 1282 1284 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1284 : Holds checkMinor 1284 1286 :=
  Span.holds (by decide +kernel)

theorem rangeMinor1254 : Holds checkMinor 1254 1286 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor1254 sectionMinor1256) (Holds.concat sectionMinor1258 sectionMinor1260)) (Holds.concat (Holds.concat sectionMinor1262 sectionMinor1264) (Holds.concat sectionMinor1266 sectionMinor1268))) (Holds.concat (Holds.concat (Holds.concat sectionMinor1270 sectionMinor1272) (Holds.concat sectionMinor1274 sectionMinor1276)) (Holds.concat (Holds.concat sectionMinor1278 sectionMinor1280) (Holds.concat sectionMinor1282 sectionMinor1284))))

end Sic4.Anchor.Replay.Roots

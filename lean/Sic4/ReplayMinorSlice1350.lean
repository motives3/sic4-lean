import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor1350 : Holds checkMinor 1350 1352 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1352 : Holds checkMinor 1352 1354 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1354 : Holds checkMinor 1354 1356 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1356 : Holds checkMinor 1356 1358 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1358 : Holds checkMinor 1358 1360 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1360 : Holds checkMinor 1360 1362 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1362 : Holds checkMinor 1362 1364 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1364 : Holds checkMinor 1364 1366 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1366 : Holds checkMinor 1366 1368 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1368 : Holds checkMinor 1368 1370 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1370 : Holds checkMinor 1370 1372 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1372 : Holds checkMinor 1372 1374 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1374 : Holds checkMinor 1374 1376 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1376 : Holds checkMinor 1376 1378 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1378 : Holds checkMinor 1378 1380 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1380 : Holds checkMinor 1380 1382 :=
  Span.holds (by decide +kernel)

theorem rangeMinor1350 : Holds checkMinor 1350 1382 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor1350 sectionMinor1352) (Holds.concat sectionMinor1354 sectionMinor1356)) (Holds.concat (Holds.concat sectionMinor1358 sectionMinor1360) (Holds.concat sectionMinor1362 sectionMinor1364))) (Holds.concat (Holds.concat (Holds.concat sectionMinor1366 sectionMinor1368) (Holds.concat sectionMinor1370 sectionMinor1372)) (Holds.concat (Holds.concat sectionMinor1374 sectionMinor1376) (Holds.concat sectionMinor1378 sectionMinor1380))))

end Sic4.Anchor.Replay.Roots

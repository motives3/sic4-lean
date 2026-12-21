import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor1382 : Holds checkMinor 1382 1384 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1384 : Holds checkMinor 1384 1386 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1386 : Holds checkMinor 1386 1388 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1388 : Holds checkMinor 1388 1390 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1390 : Holds checkMinor 1390 1392 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1392 : Holds checkMinor 1392 1394 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1394 : Holds checkMinor 1394 1396 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1396 : Holds checkMinor 1396 1398 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1398 : Holds checkMinor 1398 1400 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1400 : Holds checkMinor 1400 1402 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1402 : Holds checkMinor 1402 1404 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1404 : Holds checkMinor 1404 1406 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1406 : Holds checkMinor 1406 1408 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1408 : Holds checkMinor 1408 1410 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1410 : Holds checkMinor 1410 1412 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1412 : Holds checkMinor 1412 1414 :=
  Span.holds (by decide +kernel)

theorem rangeMinor1382 : Holds checkMinor 1382 1414 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor1382 sectionMinor1384) (Holds.concat sectionMinor1386 sectionMinor1388)) (Holds.concat (Holds.concat sectionMinor1390 sectionMinor1392) (Holds.concat sectionMinor1394 sectionMinor1396))) (Holds.concat (Holds.concat (Holds.concat sectionMinor1398 sectionMinor1400) (Holds.concat sectionMinor1402 sectionMinor1404)) (Holds.concat (Holds.concat sectionMinor1406 sectionMinor1408) (Holds.concat sectionMinor1410 sectionMinor1412))))

end Sic4.Anchor.Replay.Roots

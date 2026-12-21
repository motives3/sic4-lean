import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor1478 : Holds checkMinor 1478 1480 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1480 : Holds checkMinor 1480 1482 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1482 : Holds checkMinor 1482 1484 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1484 : Holds checkMinor 1484 1486 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1486 : Holds checkMinor 1486 1488 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1488 : Holds checkMinor 1488 1490 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1490 : Holds checkMinor 1490 1492 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1492 : Holds checkMinor 1492 1494 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1494 : Holds checkMinor 1494 1496 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1496 : Holds checkMinor 1496 1498 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1498 : Holds checkMinor 1498 1500 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1500 : Holds checkMinor 1500 1502 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1502 : Holds checkMinor 1502 1504 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1504 : Holds checkMinor 1504 1506 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1506 : Holds checkMinor 1506 1508 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1508 : Holds checkMinor 1508 1510 :=
  Span.holds (by decide +kernel)

theorem rangeMinor1478 : Holds checkMinor 1478 1510 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor1478 sectionMinor1480) (Holds.concat sectionMinor1482 sectionMinor1484)) (Holds.concat (Holds.concat sectionMinor1486 sectionMinor1488) (Holds.concat sectionMinor1490 sectionMinor1492))) (Holds.concat (Holds.concat (Holds.concat sectionMinor1494 sectionMinor1496) (Holds.concat sectionMinor1498 sectionMinor1500)) (Holds.concat (Holds.concat sectionMinor1502 sectionMinor1504) (Holds.concat sectionMinor1506 sectionMinor1508))))

end Sic4.Anchor.Replay.Roots

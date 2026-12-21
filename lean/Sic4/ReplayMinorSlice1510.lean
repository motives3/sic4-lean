import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor1510 : Holds checkMinor 1510 1512 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1512 : Holds checkMinor 1512 1514 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1514 : Holds checkMinor 1514 1516 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1516 : Holds checkMinor 1516 1518 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1518 : Holds checkMinor 1518 1520 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1520 : Holds checkMinor 1520 1522 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1522 : Holds checkMinor 1522 1524 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1524 : Holds checkMinor 1524 1526 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1526 : Holds checkMinor 1526 1528 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1528 : Holds checkMinor 1528 1530 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1530 : Holds checkMinor 1530 1532 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1532 : Holds checkMinor 1532 1534 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1534 : Holds checkMinor 1534 1536 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1536 : Holds checkMinor 1536 1538 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1538 : Holds checkMinor 1538 1540 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1540 : Holds checkMinor 1540 1542 :=
  Span.holds (by decide +kernel)

theorem rangeMinor1510 : Holds checkMinor 1510 1542 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor1510 sectionMinor1512) (Holds.concat sectionMinor1514 sectionMinor1516)) (Holds.concat (Holds.concat sectionMinor1518 sectionMinor1520) (Holds.concat sectionMinor1522 sectionMinor1524))) (Holds.concat (Holds.concat (Holds.concat sectionMinor1526 sectionMinor1528) (Holds.concat sectionMinor1530 sectionMinor1532)) (Holds.concat (Holds.concat sectionMinor1534 sectionMinor1536) (Holds.concat sectionMinor1538 sectionMinor1540))))

end Sic4.Anchor.Replay.Roots

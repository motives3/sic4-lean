import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor1542 : Holds checkMinor 1542 1544 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1544 : Holds checkMinor 1544 1546 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1546 : Holds checkMinor 1546 1548 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1548 : Holds checkMinor 1548 1550 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1550 : Holds checkMinor 1550 1552 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1552 : Holds checkMinor 1552 1554 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1554 : Holds checkMinor 1554 1556 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1556 : Holds checkMinor 1556 1558 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1558 : Holds checkMinor 1558 1560 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1560 : Holds checkMinor 1560 1562 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1562 : Holds checkMinor 1562 1564 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1564 : Holds checkMinor 1564 1566 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1566 : Holds checkMinor 1566 1568 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1568 : Holds checkMinor 1568 1570 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1570 : Holds checkMinor 1570 1572 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1572 : Holds checkMinor 1572 1574 :=
  Span.holds (by decide +kernel)

theorem rangeMinor1542 : Holds checkMinor 1542 1574 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor1542 sectionMinor1544) (Holds.concat sectionMinor1546 sectionMinor1548)) (Holds.concat (Holds.concat sectionMinor1550 sectionMinor1552) (Holds.concat sectionMinor1554 sectionMinor1556))) (Holds.concat (Holds.concat (Holds.concat sectionMinor1558 sectionMinor1560) (Holds.concat sectionMinor1562 sectionMinor1564)) (Holds.concat (Holds.concat sectionMinor1566 sectionMinor1568) (Holds.concat sectionMinor1570 sectionMinor1572))))

end Sic4.Anchor.Replay.Roots

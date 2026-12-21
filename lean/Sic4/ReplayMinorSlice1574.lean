import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor1574 : Holds checkMinor 1574 1576 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1576 : Holds checkMinor 1576 1578 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1578 : Holds checkMinor 1578 1580 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1580 : Holds checkMinor 1580 1582 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1582 : Holds checkMinor 1582 1584 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1584 : Holds checkMinor 1584 1586 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1586 : Holds checkMinor 1586 1588 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1588 : Holds checkMinor 1588 1590 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1590 : Holds checkMinor 1590 1592 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1592 : Holds checkMinor 1592 1594 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1594 : Holds checkMinor 1594 1596 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1596 : Holds checkMinor 1596 1598 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1598 : Holds checkMinor 1598 1600 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1600 : Holds checkMinor 1600 1602 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1602 : Holds checkMinor 1602 1604 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1604 : Holds checkMinor 1604 1606 :=
  Span.holds (by decide +kernel)

theorem rangeMinor1574 : Holds checkMinor 1574 1606 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor1574 sectionMinor1576) (Holds.concat sectionMinor1578 sectionMinor1580)) (Holds.concat (Holds.concat sectionMinor1582 sectionMinor1584) (Holds.concat sectionMinor1586 sectionMinor1588))) (Holds.concat (Holds.concat (Holds.concat sectionMinor1590 sectionMinor1592) (Holds.concat sectionMinor1594 sectionMinor1596)) (Holds.concat (Holds.concat sectionMinor1598 sectionMinor1600) (Holds.concat sectionMinor1602 sectionMinor1604))))

end Sic4.Anchor.Replay.Roots

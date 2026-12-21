import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor1670 : Holds checkMinor 1670 1672 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1672 : Holds checkMinor 1672 1674 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1674 : Holds checkMinor 1674 1676 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1676 : Holds checkMinor 1676 1678 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1678 : Holds checkMinor 1678 1680 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1680 : Holds checkMinor 1680 1682 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1682 : Holds checkMinor 1682 1684 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1684 : Holds checkMinor 1684 1686 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1686 : Holds checkMinor 1686 1688 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1688 : Holds checkMinor 1688 1690 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1690 : Holds checkMinor 1690 1692 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1692 : Holds checkMinor 1692 1694 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1694 : Holds checkMinor 1694 1696 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1696 : Holds checkMinor 1696 1698 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1698 : Holds checkMinor 1698 1700 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1700 : Holds checkMinor 1700 1702 :=
  Span.holds (by decide +kernel)

theorem rangeMinor1670 : Holds checkMinor 1670 1702 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor1670 sectionMinor1672) (Holds.concat sectionMinor1674 sectionMinor1676)) (Holds.concat (Holds.concat sectionMinor1678 sectionMinor1680) (Holds.concat sectionMinor1682 sectionMinor1684))) (Holds.concat (Holds.concat (Holds.concat sectionMinor1686 sectionMinor1688) (Holds.concat sectionMinor1690 sectionMinor1692)) (Holds.concat (Holds.concat sectionMinor1694 sectionMinor1696) (Holds.concat sectionMinor1698 sectionMinor1700))))

end Sic4.Anchor.Replay.Roots

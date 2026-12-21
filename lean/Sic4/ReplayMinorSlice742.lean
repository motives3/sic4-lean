import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor742 : Holds checkMinor 742 744 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor744 : Holds checkMinor 744 746 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor746 : Holds checkMinor 746 748 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor748 : Holds checkMinor 748 750 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor750 : Holds checkMinor 750 752 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor752 : Holds checkMinor 752 754 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor754 : Holds checkMinor 754 756 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor756 : Holds checkMinor 756 758 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor758 : Holds checkMinor 758 760 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor760 : Holds checkMinor 760 762 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor762 : Holds checkMinor 762 764 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor764 : Holds checkMinor 764 766 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor766 : Holds checkMinor 766 768 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor768 : Holds checkMinor 768 770 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor770 : Holds checkMinor 770 772 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor772 : Holds checkMinor 772 774 :=
  Span.holds (by decide +kernel)

theorem rangeMinor742 : Holds checkMinor 742 774 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor742 sectionMinor744) (Holds.concat sectionMinor746 sectionMinor748)) (Holds.concat (Holds.concat sectionMinor750 sectionMinor752) (Holds.concat sectionMinor754 sectionMinor756))) (Holds.concat (Holds.concat (Holds.concat sectionMinor758 sectionMinor760) (Holds.concat sectionMinor762 sectionMinor764)) (Holds.concat (Holds.concat sectionMinor766 sectionMinor768) (Holds.concat sectionMinor770 sectionMinor772))))

end Sic4.Anchor.Replay.Roots

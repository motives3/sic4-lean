import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor6758 : Holds checkMinor 6758 6760 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6760 : Holds checkMinor 6760 6762 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6762 : Holds checkMinor 6762 6764 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6764 : Holds checkMinor 6764 6766 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6766 : Holds checkMinor 6766 6768 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6768 : Holds checkMinor 6768 6770 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6770 : Holds checkMinor 6770 6772 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6772 : Holds checkMinor 6772 6774 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6774 : Holds checkMinor 6774 6776 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6776 : Holds checkMinor 6776 6778 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6778 : Holds checkMinor 6778 6780 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6780 : Holds checkMinor 6780 6782 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6782 : Holds checkMinor 6782 6784 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6784 : Holds checkMinor 6784 6786 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6786 : Holds checkMinor 6786 6788 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6788 : Holds checkMinor 6788 6790 :=
  Span.holds (by decide +kernel)

theorem rangeMinor6758 : Holds checkMinor 6758 6790 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor6758 sectionMinor6760) (Holds.concat sectionMinor6762 sectionMinor6764)) (Holds.concat (Holds.concat sectionMinor6766 sectionMinor6768) (Holds.concat sectionMinor6770 sectionMinor6772))) (Holds.concat (Holds.concat (Holds.concat sectionMinor6774 sectionMinor6776) (Holds.concat sectionMinor6778 sectionMinor6780)) (Holds.concat (Holds.concat sectionMinor6782 sectionMinor6784) (Holds.concat sectionMinor6786 sectionMinor6788))))

end Sic4.Anchor.Replay.Roots

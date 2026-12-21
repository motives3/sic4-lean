import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor774 : Holds checkMinor 774 776 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor776 : Holds checkMinor 776 778 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor778 : Holds checkMinor 778 780 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor780 : Holds checkMinor 780 782 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor782 : Holds checkMinor 782 784 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor784 : Holds checkMinor 784 786 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor786 : Holds checkMinor 786 788 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor788 : Holds checkMinor 788 790 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor790 : Holds checkMinor 790 792 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor792 : Holds checkMinor 792 794 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor794 : Holds checkMinor 794 796 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor796 : Holds checkMinor 796 798 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor798 : Holds checkMinor 798 800 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor800 : Holds checkMinor 800 802 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor802 : Holds checkMinor 802 804 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor804 : Holds checkMinor 804 806 :=
  Span.holds (by decide +kernel)

theorem rangeMinor774 : Holds checkMinor 774 806 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor774 sectionMinor776) (Holds.concat sectionMinor778 sectionMinor780)) (Holds.concat (Holds.concat sectionMinor782 sectionMinor784) (Holds.concat sectionMinor786 sectionMinor788))) (Holds.concat (Holds.concat (Holds.concat sectionMinor790 sectionMinor792) (Holds.concat sectionMinor794 sectionMinor796)) (Holds.concat (Holds.concat sectionMinor798 sectionMinor800) (Holds.concat sectionMinor802 sectionMinor804))))

end Sic4.Anchor.Replay.Roots

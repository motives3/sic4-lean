import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor5766 : Holds checkMinor 5766 5768 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5768 : Holds checkMinor 5768 5770 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5770 : Holds checkMinor 5770 5772 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5772 : Holds checkMinor 5772 5774 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5774 : Holds checkMinor 5774 5776 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5776 : Holds checkMinor 5776 5778 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5778 : Holds checkMinor 5778 5780 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5780 : Holds checkMinor 5780 5782 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5782 : Holds checkMinor 5782 5784 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5784 : Holds checkMinor 5784 5786 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5786 : Holds checkMinor 5786 5788 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5788 : Holds checkMinor 5788 5790 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5790 : Holds checkMinor 5790 5792 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5792 : Holds checkMinor 5792 5794 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5794 : Holds checkMinor 5794 5796 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5796 : Holds checkMinor 5796 5798 :=
  Span.holds (by decide +kernel)

theorem rangeMinor5766 : Holds checkMinor 5766 5798 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor5766 sectionMinor5768) (Holds.concat sectionMinor5770 sectionMinor5772)) (Holds.concat (Holds.concat sectionMinor5774 sectionMinor5776) (Holds.concat sectionMinor5778 sectionMinor5780))) (Holds.concat (Holds.concat (Holds.concat sectionMinor5782 sectionMinor5784) (Holds.concat sectionMinor5786 sectionMinor5788)) (Holds.concat (Holds.concat sectionMinor5790 sectionMinor5792) (Holds.concat sectionMinor5794 sectionMinor5796))))

end Sic4.Anchor.Replay.Roots

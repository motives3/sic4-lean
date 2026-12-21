import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor710 : Holds checkMinor 710 712 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor712 : Holds checkMinor 712 714 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor714 : Holds checkMinor 714 716 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor716 : Holds checkMinor 716 718 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor718 : Holds checkMinor 718 720 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor720 : Holds checkMinor 720 722 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor722 : Holds checkMinor 722 724 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor724 : Holds checkMinor 724 726 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor726 : Holds checkMinor 726 728 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor728 : Holds checkMinor 728 730 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor730 : Holds checkMinor 730 732 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor732 : Holds checkMinor 732 734 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor734 : Holds checkMinor 734 736 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor736 : Holds checkMinor 736 738 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor738 : Holds checkMinor 738 740 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor740 : Holds checkMinor 740 742 :=
  Span.holds (by decide +kernel)

theorem rangeMinor710 : Holds checkMinor 710 742 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor710 sectionMinor712) (Holds.concat sectionMinor714 sectionMinor716)) (Holds.concat (Holds.concat sectionMinor718 sectionMinor720) (Holds.concat sectionMinor722 sectionMinor724))) (Holds.concat (Holds.concat (Holds.concat sectionMinor726 sectionMinor728) (Holds.concat sectionMinor730 sectionMinor732)) (Holds.concat (Holds.concat sectionMinor734 sectionMinor736) (Holds.concat sectionMinor738 sectionMinor740))))

end Sic4.Anchor.Replay.Roots

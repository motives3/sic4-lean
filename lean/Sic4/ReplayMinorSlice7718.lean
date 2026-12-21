import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor7718 : Holds checkMinor 7718 7720 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7720 : Holds checkMinor 7720 7722 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7722 : Holds checkMinor 7722 7724 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7724 : Holds checkMinor 7724 7726 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7726 : Holds checkMinor 7726 7728 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7728 : Holds checkMinor 7728 7730 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7730 : Holds checkMinor 7730 7732 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7732 : Holds checkMinor 7732 7734 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7734 : Holds checkMinor 7734 7736 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7736 : Holds checkMinor 7736 7738 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7738 : Holds checkMinor 7738 7740 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7740 : Holds checkMinor 7740 7742 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7742 : Holds checkMinor 7742 7744 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7744 : Holds checkMinor 7744 7746 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7746 : Holds checkMinor 7746 7748 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7748 : Holds checkMinor 7748 7750 :=
  Span.holds (by decide +kernel)

theorem rangeMinor7718 : Holds checkMinor 7718 7750 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor7718 sectionMinor7720) (Holds.concat sectionMinor7722 sectionMinor7724)) (Holds.concat (Holds.concat sectionMinor7726 sectionMinor7728) (Holds.concat sectionMinor7730 sectionMinor7732))) (Holds.concat (Holds.concat (Holds.concat sectionMinor7734 sectionMinor7736) (Holds.concat sectionMinor7738 sectionMinor7740)) (Holds.concat (Holds.concat sectionMinor7742 sectionMinor7744) (Holds.concat sectionMinor7746 sectionMinor7748))))

end Sic4.Anchor.Replay.Roots

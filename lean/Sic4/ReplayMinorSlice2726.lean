import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor2726 : Holds checkMinor 2726 2728 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2728 : Holds checkMinor 2728 2730 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2730 : Holds checkMinor 2730 2732 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2732 : Holds checkMinor 2732 2734 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2734 : Holds checkMinor 2734 2736 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2736 : Holds checkMinor 2736 2738 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2738 : Holds checkMinor 2738 2740 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2740 : Holds checkMinor 2740 2742 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2742 : Holds checkMinor 2742 2744 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2744 : Holds checkMinor 2744 2746 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2746 : Holds checkMinor 2746 2748 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2748 : Holds checkMinor 2748 2750 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2750 : Holds checkMinor 2750 2752 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2752 : Holds checkMinor 2752 2754 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2754 : Holds checkMinor 2754 2756 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2756 : Holds checkMinor 2756 2758 :=
  Span.holds (by decide +kernel)

theorem rangeMinor2726 : Holds checkMinor 2726 2758 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor2726 sectionMinor2728) (Holds.concat sectionMinor2730 sectionMinor2732)) (Holds.concat (Holds.concat sectionMinor2734 sectionMinor2736) (Holds.concat sectionMinor2738 sectionMinor2740))) (Holds.concat (Holds.concat (Holds.concat sectionMinor2742 sectionMinor2744) (Holds.concat sectionMinor2746 sectionMinor2748)) (Holds.concat (Holds.concat sectionMinor2750 sectionMinor2752) (Holds.concat sectionMinor2754 sectionMinor2756))))

end Sic4.Anchor.Replay.Roots

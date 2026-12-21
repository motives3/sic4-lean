import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor2790 : Holds checkMinor 2790 2792 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2792 : Holds checkMinor 2792 2794 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2794 : Holds checkMinor 2794 2796 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2796 : Holds checkMinor 2796 2798 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2798 : Holds checkMinor 2798 2800 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2800 : Holds checkMinor 2800 2802 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2802 : Holds checkMinor 2802 2804 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2804 : Holds checkMinor 2804 2806 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2806 : Holds checkMinor 2806 2808 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2808 : Holds checkMinor 2808 2810 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2810 : Holds checkMinor 2810 2812 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2812 : Holds checkMinor 2812 2814 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2814 : Holds checkMinor 2814 2816 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2816 : Holds checkMinor 2816 2818 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2818 : Holds checkMinor 2818 2820 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2820 : Holds checkMinor 2820 2822 :=
  Span.holds (by decide +kernel)

theorem rangeMinor2790 : Holds checkMinor 2790 2822 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor2790 sectionMinor2792) (Holds.concat sectionMinor2794 sectionMinor2796)) (Holds.concat (Holds.concat sectionMinor2798 sectionMinor2800) (Holds.concat sectionMinor2802 sectionMinor2804))) (Holds.concat (Holds.concat (Holds.concat sectionMinor2806 sectionMinor2808) (Holds.concat sectionMinor2810 sectionMinor2812)) (Holds.concat (Holds.concat sectionMinor2814 sectionMinor2816) (Holds.concat sectionMinor2818 sectionMinor2820))))

end Sic4.Anchor.Replay.Roots

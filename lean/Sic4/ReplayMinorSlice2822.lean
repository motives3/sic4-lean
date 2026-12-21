import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor2822 : Holds checkMinor 2822 2824 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2824 : Holds checkMinor 2824 2826 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2826 : Holds checkMinor 2826 2828 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2828 : Holds checkMinor 2828 2830 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2830 : Holds checkMinor 2830 2832 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2832 : Holds checkMinor 2832 2834 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2834 : Holds checkMinor 2834 2836 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2836 : Holds checkMinor 2836 2838 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2838 : Holds checkMinor 2838 2840 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2840 : Holds checkMinor 2840 2842 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2842 : Holds checkMinor 2842 2844 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2844 : Holds checkMinor 2844 2846 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2846 : Holds checkMinor 2846 2848 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2848 : Holds checkMinor 2848 2850 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2850 : Holds checkMinor 2850 2852 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2852 : Holds checkMinor 2852 2854 :=
  Span.holds (by decide +kernel)

theorem rangeMinor2822 : Holds checkMinor 2822 2854 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor2822 sectionMinor2824) (Holds.concat sectionMinor2826 sectionMinor2828)) (Holds.concat (Holds.concat sectionMinor2830 sectionMinor2832) (Holds.concat sectionMinor2834 sectionMinor2836))) (Holds.concat (Holds.concat (Holds.concat sectionMinor2838 sectionMinor2840) (Holds.concat sectionMinor2842 sectionMinor2844)) (Holds.concat (Holds.concat sectionMinor2846 sectionMinor2848) (Holds.concat sectionMinor2850 sectionMinor2852))))

end Sic4.Anchor.Replay.Roots

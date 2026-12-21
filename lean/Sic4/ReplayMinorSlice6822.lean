import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor6822 : Holds checkMinor 6822 6824 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6824 : Holds checkMinor 6824 6826 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6826 : Holds checkMinor 6826 6828 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6828 : Holds checkMinor 6828 6830 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6830 : Holds checkMinor 6830 6832 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6832 : Holds checkMinor 6832 6834 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6834 : Holds checkMinor 6834 6836 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6836 : Holds checkMinor 6836 6838 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6838 : Holds checkMinor 6838 6840 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6840 : Holds checkMinor 6840 6842 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6842 : Holds checkMinor 6842 6844 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6844 : Holds checkMinor 6844 6846 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6846 : Holds checkMinor 6846 6848 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6848 : Holds checkMinor 6848 6850 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6850 : Holds checkMinor 6850 6852 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6852 : Holds checkMinor 6852 6854 :=
  Span.holds (by decide +kernel)

theorem rangeMinor6822 : Holds checkMinor 6822 6854 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor6822 sectionMinor6824) (Holds.concat sectionMinor6826 sectionMinor6828)) (Holds.concat (Holds.concat sectionMinor6830 sectionMinor6832) (Holds.concat sectionMinor6834 sectionMinor6836))) (Holds.concat (Holds.concat (Holds.concat sectionMinor6838 sectionMinor6840) (Holds.concat sectionMinor6842 sectionMinor6844)) (Holds.concat (Holds.concat sectionMinor6846 sectionMinor6848) (Holds.concat sectionMinor6850 sectionMinor6852))))

end Sic4.Anchor.Replay.Roots

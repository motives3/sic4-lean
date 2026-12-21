import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor2630 : Holds checkMinor 2630 2632 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2632 : Holds checkMinor 2632 2634 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2634 : Holds checkMinor 2634 2636 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2636 : Holds checkMinor 2636 2638 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2638 : Holds checkMinor 2638 2640 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2640 : Holds checkMinor 2640 2642 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2642 : Holds checkMinor 2642 2644 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2644 : Holds checkMinor 2644 2646 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2646 : Holds checkMinor 2646 2648 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2648 : Holds checkMinor 2648 2650 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2650 : Holds checkMinor 2650 2652 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2652 : Holds checkMinor 2652 2654 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2654 : Holds checkMinor 2654 2656 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2656 : Holds checkMinor 2656 2658 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2658 : Holds checkMinor 2658 2660 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2660 : Holds checkMinor 2660 2662 :=
  Span.holds (by decide +kernel)

theorem rangeMinor2630 : Holds checkMinor 2630 2662 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor2630 sectionMinor2632) (Holds.concat sectionMinor2634 sectionMinor2636)) (Holds.concat (Holds.concat sectionMinor2638 sectionMinor2640) (Holds.concat sectionMinor2642 sectionMinor2644))) (Holds.concat (Holds.concat (Holds.concat sectionMinor2646 sectionMinor2648) (Holds.concat sectionMinor2650 sectionMinor2652)) (Holds.concat (Holds.concat sectionMinor2654 sectionMinor2656) (Holds.concat sectionMinor2658 sectionMinor2660))))

end Sic4.Anchor.Replay.Roots

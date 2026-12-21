import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor2662 : Holds checkMinor 2662 2664 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2664 : Holds checkMinor 2664 2666 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2666 : Holds checkMinor 2666 2668 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2668 : Holds checkMinor 2668 2670 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2670 : Holds checkMinor 2670 2672 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2672 : Holds checkMinor 2672 2674 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2674 : Holds checkMinor 2674 2676 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2676 : Holds checkMinor 2676 2678 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2678 : Holds checkMinor 2678 2680 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2680 : Holds checkMinor 2680 2682 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2682 : Holds checkMinor 2682 2684 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2684 : Holds checkMinor 2684 2686 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2686 : Holds checkMinor 2686 2688 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2688 : Holds checkMinor 2688 2690 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2690 : Holds checkMinor 2690 2692 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2692 : Holds checkMinor 2692 2694 :=
  Span.holds (by decide +kernel)

theorem rangeMinor2662 : Holds checkMinor 2662 2694 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor2662 sectionMinor2664) (Holds.concat sectionMinor2666 sectionMinor2668)) (Holds.concat (Holds.concat sectionMinor2670 sectionMinor2672) (Holds.concat sectionMinor2674 sectionMinor2676))) (Holds.concat (Holds.concat (Holds.concat sectionMinor2678 sectionMinor2680) (Holds.concat sectionMinor2682 sectionMinor2684)) (Holds.concat (Holds.concat sectionMinor2686 sectionMinor2688) (Holds.concat sectionMinor2690 sectionMinor2692))))

end Sic4.Anchor.Replay.Roots

import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor2598 : Holds checkMinor 2598 2600 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2600 : Holds checkMinor 2600 2602 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2602 : Holds checkMinor 2602 2604 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2604 : Holds checkMinor 2604 2606 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2606 : Holds checkMinor 2606 2608 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2608 : Holds checkMinor 2608 2610 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2610 : Holds checkMinor 2610 2612 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2612 : Holds checkMinor 2612 2614 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2614 : Holds checkMinor 2614 2616 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2616 : Holds checkMinor 2616 2618 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2618 : Holds checkMinor 2618 2620 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2620 : Holds checkMinor 2620 2622 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2622 : Holds checkMinor 2622 2624 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2624 : Holds checkMinor 2624 2626 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2626 : Holds checkMinor 2626 2628 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2628 : Holds checkMinor 2628 2630 :=
  Span.holds (by decide +kernel)

theorem rangeMinor2598 : Holds checkMinor 2598 2630 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor2598 sectionMinor2600) (Holds.concat sectionMinor2602 sectionMinor2604)) (Holds.concat (Holds.concat sectionMinor2606 sectionMinor2608) (Holds.concat sectionMinor2610 sectionMinor2612))) (Holds.concat (Holds.concat (Holds.concat sectionMinor2614 sectionMinor2616) (Holds.concat sectionMinor2618 sectionMinor2620)) (Holds.concat (Holds.concat sectionMinor2622 sectionMinor2624) (Holds.concat sectionMinor2626 sectionMinor2628))))

end Sic4.Anchor.Replay.Roots

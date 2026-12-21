import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor2566 : Holds checkMinor 2566 2568 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2568 : Holds checkMinor 2568 2570 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2570 : Holds checkMinor 2570 2572 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2572 : Holds checkMinor 2572 2574 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2574 : Holds checkMinor 2574 2576 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2576 : Holds checkMinor 2576 2578 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2578 : Holds checkMinor 2578 2580 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2580 : Holds checkMinor 2580 2582 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2582 : Holds checkMinor 2582 2584 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2584 : Holds checkMinor 2584 2586 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2586 : Holds checkMinor 2586 2588 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2588 : Holds checkMinor 2588 2590 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2590 : Holds checkMinor 2590 2592 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2592 : Holds checkMinor 2592 2594 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2594 : Holds checkMinor 2594 2596 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2596 : Holds checkMinor 2596 2598 :=
  Span.holds (by decide +kernel)

theorem rangeMinor2566 : Holds checkMinor 2566 2598 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor2566 sectionMinor2568) (Holds.concat sectionMinor2570 sectionMinor2572)) (Holds.concat (Holds.concat sectionMinor2574 sectionMinor2576) (Holds.concat sectionMinor2578 sectionMinor2580))) (Holds.concat (Holds.concat (Holds.concat sectionMinor2582 sectionMinor2584) (Holds.concat sectionMinor2586 sectionMinor2588)) (Holds.concat (Holds.concat sectionMinor2590 sectionMinor2592) (Holds.concat sectionMinor2594 sectionMinor2596))))

end Sic4.Anchor.Replay.Roots

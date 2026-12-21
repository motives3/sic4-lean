import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor2534 : Holds checkMinor 2534 2536 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2536 : Holds checkMinor 2536 2538 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2538 : Holds checkMinor 2538 2540 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2540 : Holds checkMinor 2540 2542 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2542 : Holds checkMinor 2542 2544 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2544 : Holds checkMinor 2544 2546 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2546 : Holds checkMinor 2546 2548 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2548 : Holds checkMinor 2548 2550 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2550 : Holds checkMinor 2550 2552 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2552 : Holds checkMinor 2552 2554 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2554 : Holds checkMinor 2554 2556 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2556 : Holds checkMinor 2556 2558 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2558 : Holds checkMinor 2558 2560 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2560 : Holds checkMinor 2560 2562 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2562 : Holds checkMinor 2562 2564 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2564 : Holds checkMinor 2564 2566 :=
  Span.holds (by decide +kernel)

theorem rangeMinor2534 : Holds checkMinor 2534 2566 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor2534 sectionMinor2536) (Holds.concat sectionMinor2538 sectionMinor2540)) (Holds.concat (Holds.concat sectionMinor2542 sectionMinor2544) (Holds.concat sectionMinor2546 sectionMinor2548))) (Holds.concat (Holds.concat (Holds.concat sectionMinor2550 sectionMinor2552) (Holds.concat sectionMinor2554 sectionMinor2556)) (Holds.concat (Holds.concat sectionMinor2558 sectionMinor2560) (Holds.concat sectionMinor2562 sectionMinor2564))))

end Sic4.Anchor.Replay.Roots

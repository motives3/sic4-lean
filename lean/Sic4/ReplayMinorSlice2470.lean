import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor2470 : Holds checkMinor 2470 2472 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2472 : Holds checkMinor 2472 2474 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2474 : Holds checkMinor 2474 2476 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2476 : Holds checkMinor 2476 2478 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2478 : Holds checkMinor 2478 2480 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2480 : Holds checkMinor 2480 2482 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2482 : Holds checkMinor 2482 2484 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2484 : Holds checkMinor 2484 2486 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2486 : Holds checkMinor 2486 2488 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2488 : Holds checkMinor 2488 2490 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2490 : Holds checkMinor 2490 2492 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2492 : Holds checkMinor 2492 2494 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2494 : Holds checkMinor 2494 2496 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2496 : Holds checkMinor 2496 2498 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2498 : Holds checkMinor 2498 2500 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2500 : Holds checkMinor 2500 2502 :=
  Span.holds (by decide +kernel)

theorem rangeMinor2470 : Holds checkMinor 2470 2502 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor2470 sectionMinor2472) (Holds.concat sectionMinor2474 sectionMinor2476)) (Holds.concat (Holds.concat sectionMinor2478 sectionMinor2480) (Holds.concat sectionMinor2482 sectionMinor2484))) (Holds.concat (Holds.concat (Holds.concat sectionMinor2486 sectionMinor2488) (Holds.concat sectionMinor2490 sectionMinor2492)) (Holds.concat (Holds.concat sectionMinor2494 sectionMinor2496) (Holds.concat sectionMinor2498 sectionMinor2500))))

end Sic4.Anchor.Replay.Roots

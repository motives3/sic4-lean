import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor2438 : Holds checkMinor 2438 2440 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2440 : Holds checkMinor 2440 2442 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2442 : Holds checkMinor 2442 2444 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2444 : Holds checkMinor 2444 2446 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2446 : Holds checkMinor 2446 2448 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2448 : Holds checkMinor 2448 2450 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2450 : Holds checkMinor 2450 2452 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2452 : Holds checkMinor 2452 2454 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2454 : Holds checkMinor 2454 2456 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2456 : Holds checkMinor 2456 2458 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2458 : Holds checkMinor 2458 2460 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2460 : Holds checkMinor 2460 2462 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2462 : Holds checkMinor 2462 2464 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2464 : Holds checkMinor 2464 2466 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2466 : Holds checkMinor 2466 2468 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2468 : Holds checkMinor 2468 2470 :=
  Span.holds (by decide +kernel)

theorem rangeMinor2438 : Holds checkMinor 2438 2470 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor2438 sectionMinor2440) (Holds.concat sectionMinor2442 sectionMinor2444)) (Holds.concat (Holds.concat sectionMinor2446 sectionMinor2448) (Holds.concat sectionMinor2450 sectionMinor2452))) (Holds.concat (Holds.concat (Holds.concat sectionMinor2454 sectionMinor2456) (Holds.concat sectionMinor2458 sectionMinor2460)) (Holds.concat (Holds.concat sectionMinor2462 sectionMinor2464) (Holds.concat sectionMinor2466 sectionMinor2468))))

end Sic4.Anchor.Replay.Roots

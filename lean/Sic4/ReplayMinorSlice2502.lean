import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor2502 : Holds checkMinor 2502 2504 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2504 : Holds checkMinor 2504 2506 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2506 : Holds checkMinor 2506 2508 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2508 : Holds checkMinor 2508 2510 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2510 : Holds checkMinor 2510 2512 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2512 : Holds checkMinor 2512 2514 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2514 : Holds checkMinor 2514 2516 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2516 : Holds checkMinor 2516 2518 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2518 : Holds checkMinor 2518 2520 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2520 : Holds checkMinor 2520 2522 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2522 : Holds checkMinor 2522 2524 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2524 : Holds checkMinor 2524 2526 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2526 : Holds checkMinor 2526 2528 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2528 : Holds checkMinor 2528 2530 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2530 : Holds checkMinor 2530 2532 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2532 : Holds checkMinor 2532 2534 :=
  Span.holds (by decide +kernel)

theorem rangeMinor2502 : Holds checkMinor 2502 2534 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor2502 sectionMinor2504) (Holds.concat sectionMinor2506 sectionMinor2508)) (Holds.concat (Holds.concat sectionMinor2510 sectionMinor2512) (Holds.concat sectionMinor2514 sectionMinor2516))) (Holds.concat (Holds.concat (Holds.concat sectionMinor2518 sectionMinor2520) (Holds.concat sectionMinor2522 sectionMinor2524)) (Holds.concat (Holds.concat sectionMinor2526 sectionMinor2528) (Holds.concat sectionMinor2530 sectionMinor2532))))

end Sic4.Anchor.Replay.Roots

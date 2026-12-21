import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor6502 : Holds checkMinor 6502 6504 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6504 : Holds checkMinor 6504 6506 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6506 : Holds checkMinor 6506 6508 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6508 : Holds checkMinor 6508 6510 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6510 : Holds checkMinor 6510 6512 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6512 : Holds checkMinor 6512 6514 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6514 : Holds checkMinor 6514 6516 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6516 : Holds checkMinor 6516 6518 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6518 : Holds checkMinor 6518 6520 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6520 : Holds checkMinor 6520 6522 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6522 : Holds checkMinor 6522 6524 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6524 : Holds checkMinor 6524 6526 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6526 : Holds checkMinor 6526 6528 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6528 : Holds checkMinor 6528 6530 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6530 : Holds checkMinor 6530 6532 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6532 : Holds checkMinor 6532 6534 :=
  Span.holds (by decide +kernel)

theorem rangeMinor6502 : Holds checkMinor 6502 6534 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor6502 sectionMinor6504) (Holds.concat sectionMinor6506 sectionMinor6508)) (Holds.concat (Holds.concat sectionMinor6510 sectionMinor6512) (Holds.concat sectionMinor6514 sectionMinor6516))) (Holds.concat (Holds.concat (Holds.concat sectionMinor6518 sectionMinor6520) (Holds.concat sectionMinor6522 sectionMinor6524)) (Holds.concat (Holds.concat sectionMinor6526 sectionMinor6528) (Holds.concat sectionMinor6530 sectionMinor6532))))

end Sic4.Anchor.Replay.Roots

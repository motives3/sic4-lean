import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor6470 : Holds checkMinor 6470 6472 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6472 : Holds checkMinor 6472 6474 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6474 : Holds checkMinor 6474 6476 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6476 : Holds checkMinor 6476 6478 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6478 : Holds checkMinor 6478 6480 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6480 : Holds checkMinor 6480 6482 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6482 : Holds checkMinor 6482 6484 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6484 : Holds checkMinor 6484 6486 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6486 : Holds checkMinor 6486 6488 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6488 : Holds checkMinor 6488 6490 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6490 : Holds checkMinor 6490 6492 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6492 : Holds checkMinor 6492 6494 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6494 : Holds checkMinor 6494 6496 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6496 : Holds checkMinor 6496 6498 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6498 : Holds checkMinor 6498 6500 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6500 : Holds checkMinor 6500 6502 :=
  Span.holds (by decide +kernel)

theorem rangeMinor6470 : Holds checkMinor 6470 6502 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor6470 sectionMinor6472) (Holds.concat sectionMinor6474 sectionMinor6476)) (Holds.concat (Holds.concat sectionMinor6478 sectionMinor6480) (Holds.concat sectionMinor6482 sectionMinor6484))) (Holds.concat (Holds.concat (Holds.concat sectionMinor6486 sectionMinor6488) (Holds.concat sectionMinor6490 sectionMinor6492)) (Holds.concat (Holds.concat sectionMinor6494 sectionMinor6496) (Holds.concat sectionMinor6498 sectionMinor6500))))

end Sic4.Anchor.Replay.Roots

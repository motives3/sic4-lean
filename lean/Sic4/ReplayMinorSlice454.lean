import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor454 : Holds checkMinor 454 456 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor456 : Holds checkMinor 456 458 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor458 : Holds checkMinor 458 460 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor460 : Holds checkMinor 460 462 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor462 : Holds checkMinor 462 464 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor464 : Holds checkMinor 464 466 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor466 : Holds checkMinor 466 468 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor468 : Holds checkMinor 468 470 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor470 : Holds checkMinor 470 472 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor472 : Holds checkMinor 472 474 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor474 : Holds checkMinor 474 476 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor476 : Holds checkMinor 476 478 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor478 : Holds checkMinor 478 480 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor480 : Holds checkMinor 480 482 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor482 : Holds checkMinor 482 484 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor484 : Holds checkMinor 484 486 :=
  Span.holds (by decide +kernel)

theorem rangeMinor454 : Holds checkMinor 454 486 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor454 sectionMinor456) (Holds.concat sectionMinor458 sectionMinor460)) (Holds.concat (Holds.concat sectionMinor462 sectionMinor464) (Holds.concat sectionMinor466 sectionMinor468))) (Holds.concat (Holds.concat (Holds.concat sectionMinor470 sectionMinor472) (Holds.concat sectionMinor474 sectionMinor476)) (Holds.concat (Holds.concat sectionMinor478 sectionMinor480) (Holds.concat sectionMinor482 sectionMinor484))))

end Sic4.Anchor.Replay.Roots

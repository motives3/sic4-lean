import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor486 : Holds checkMinor 486 488 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor488 : Holds checkMinor 488 490 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor490 : Holds checkMinor 490 492 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor492 : Holds checkMinor 492 494 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor494 : Holds checkMinor 494 496 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor496 : Holds checkMinor 496 498 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor498 : Holds checkMinor 498 500 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor500 : Holds checkMinor 500 502 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor502 : Holds checkMinor 502 504 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor504 : Holds checkMinor 504 506 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor506 : Holds checkMinor 506 508 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor508 : Holds checkMinor 508 510 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor510 : Holds checkMinor 510 512 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor512 : Holds checkMinor 512 514 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor514 : Holds checkMinor 514 516 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor516 : Holds checkMinor 516 518 :=
  Span.holds (by decide +kernel)

theorem rangeMinor486 : Holds checkMinor 486 518 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor486 sectionMinor488) (Holds.concat sectionMinor490 sectionMinor492)) (Holds.concat (Holds.concat sectionMinor494 sectionMinor496) (Holds.concat sectionMinor498 sectionMinor500))) (Holds.concat (Holds.concat (Holds.concat sectionMinor502 sectionMinor504) (Holds.concat sectionMinor506 sectionMinor508)) (Holds.concat (Holds.concat sectionMinor510 sectionMinor512) (Holds.concat sectionMinor514 sectionMinor516))))

end Sic4.Anchor.Replay.Roots

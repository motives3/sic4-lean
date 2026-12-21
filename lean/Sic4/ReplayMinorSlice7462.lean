import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor7462 : Holds checkMinor 7462 7464 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7464 : Holds checkMinor 7464 7466 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7466 : Holds checkMinor 7466 7468 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7468 : Holds checkMinor 7468 7470 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7470 : Holds checkMinor 7470 7472 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7472 : Holds checkMinor 7472 7474 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7474 : Holds checkMinor 7474 7476 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7476 : Holds checkMinor 7476 7478 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7478 : Holds checkMinor 7478 7480 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7480 : Holds checkMinor 7480 7482 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7482 : Holds checkMinor 7482 7484 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7484 : Holds checkMinor 7484 7486 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7486 : Holds checkMinor 7486 7488 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7488 : Holds checkMinor 7488 7490 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7490 : Holds checkMinor 7490 7492 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7492 : Holds checkMinor 7492 7494 :=
  Span.holds (by decide +kernel)

theorem rangeMinor7462 : Holds checkMinor 7462 7494 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor7462 sectionMinor7464) (Holds.concat sectionMinor7466 sectionMinor7468)) (Holds.concat (Holds.concat sectionMinor7470 sectionMinor7472) (Holds.concat sectionMinor7474 sectionMinor7476))) (Holds.concat (Holds.concat (Holds.concat sectionMinor7478 sectionMinor7480) (Holds.concat sectionMinor7482 sectionMinor7484)) (Holds.concat (Holds.concat sectionMinor7486 sectionMinor7488) (Holds.concat sectionMinor7490 sectionMinor7492))))

end Sic4.Anchor.Replay.Roots

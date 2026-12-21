import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor4486 : Holds checkMinor 4486 4488 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4488 : Holds checkMinor 4488 4490 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4490 : Holds checkMinor 4490 4492 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4492 : Holds checkMinor 4492 4494 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4494 : Holds checkMinor 4494 4496 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4496 : Holds checkMinor 4496 4498 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4498 : Holds checkMinor 4498 4500 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4500 : Holds checkMinor 4500 4502 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4502 : Holds checkMinor 4502 4504 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4504 : Holds checkMinor 4504 4506 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4506 : Holds checkMinor 4506 4508 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4508 : Holds checkMinor 4508 4510 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4510 : Holds checkMinor 4510 4512 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4512 : Holds checkMinor 4512 4514 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4514 : Holds checkMinor 4514 4516 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4516 : Holds checkMinor 4516 4518 :=
  Span.holds (by decide +kernel)

theorem rangeMinor4486 : Holds checkMinor 4486 4518 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor4486 sectionMinor4488) (Holds.concat sectionMinor4490 sectionMinor4492)) (Holds.concat (Holds.concat sectionMinor4494 sectionMinor4496) (Holds.concat sectionMinor4498 sectionMinor4500))) (Holds.concat (Holds.concat (Holds.concat sectionMinor4502 sectionMinor4504) (Holds.concat sectionMinor4506 sectionMinor4508)) (Holds.concat (Holds.concat sectionMinor4510 sectionMinor4512) (Holds.concat sectionMinor4514 sectionMinor4516))))

end Sic4.Anchor.Replay.Roots

import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor3494 : Holds checkMinor 3494 3496 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3496 : Holds checkMinor 3496 3498 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3498 : Holds checkMinor 3498 3500 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3500 : Holds checkMinor 3500 3502 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3502 : Holds checkMinor 3502 3504 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3504 : Holds checkMinor 3504 3506 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3506 : Holds checkMinor 3506 3508 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3508 : Holds checkMinor 3508 3510 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3510 : Holds checkMinor 3510 3512 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3512 : Holds checkMinor 3512 3514 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3514 : Holds checkMinor 3514 3516 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3516 : Holds checkMinor 3516 3518 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3518 : Holds checkMinor 3518 3520 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3520 : Holds checkMinor 3520 3522 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3522 : Holds checkMinor 3522 3524 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3524 : Holds checkMinor 3524 3526 :=
  Span.holds (by decide +kernel)

theorem rangeMinor3494 : Holds checkMinor 3494 3526 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor3494 sectionMinor3496) (Holds.concat sectionMinor3498 sectionMinor3500)) (Holds.concat (Holds.concat sectionMinor3502 sectionMinor3504) (Holds.concat sectionMinor3506 sectionMinor3508))) (Holds.concat (Holds.concat (Holds.concat sectionMinor3510 sectionMinor3512) (Holds.concat sectionMinor3514 sectionMinor3516)) (Holds.concat (Holds.concat sectionMinor3518 sectionMinor3520) (Holds.concat sectionMinor3522 sectionMinor3524))))

end Sic4.Anchor.Replay.Roots

import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor7494 : Holds checkMinor 7494 7496 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7496 : Holds checkMinor 7496 7498 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7498 : Holds checkMinor 7498 7500 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7500 : Holds checkMinor 7500 7502 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7502 : Holds checkMinor 7502 7504 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7504 : Holds checkMinor 7504 7506 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7506 : Holds checkMinor 7506 7508 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7508 : Holds checkMinor 7508 7510 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7510 : Holds checkMinor 7510 7512 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7512 : Holds checkMinor 7512 7514 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7514 : Holds checkMinor 7514 7516 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7516 : Holds checkMinor 7516 7518 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7518 : Holds checkMinor 7518 7520 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7520 : Holds checkMinor 7520 7522 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7522 : Holds checkMinor 7522 7524 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7524 : Holds checkMinor 7524 7526 :=
  Span.holds (by decide +kernel)

theorem rangeMinor7494 : Holds checkMinor 7494 7526 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor7494 sectionMinor7496) (Holds.concat sectionMinor7498 sectionMinor7500)) (Holds.concat (Holds.concat sectionMinor7502 sectionMinor7504) (Holds.concat sectionMinor7506 sectionMinor7508))) (Holds.concat (Holds.concat (Holds.concat sectionMinor7510 sectionMinor7512) (Holds.concat sectionMinor7514 sectionMinor7516)) (Holds.concat (Holds.concat sectionMinor7518 sectionMinor7520) (Holds.concat sectionMinor7522 sectionMinor7524))))

end Sic4.Anchor.Replay.Roots

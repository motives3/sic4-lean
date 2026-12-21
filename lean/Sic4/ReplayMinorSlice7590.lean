import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor7590 : Holds checkMinor 7590 7592 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7592 : Holds checkMinor 7592 7594 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7594 : Holds checkMinor 7594 7596 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7596 : Holds checkMinor 7596 7598 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7598 : Holds checkMinor 7598 7600 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7600 : Holds checkMinor 7600 7602 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7602 : Holds checkMinor 7602 7604 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7604 : Holds checkMinor 7604 7606 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7606 : Holds checkMinor 7606 7608 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7608 : Holds checkMinor 7608 7610 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7610 : Holds checkMinor 7610 7612 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7612 : Holds checkMinor 7612 7614 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7614 : Holds checkMinor 7614 7616 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7616 : Holds checkMinor 7616 7618 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7618 : Holds checkMinor 7618 7620 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7620 : Holds checkMinor 7620 7622 :=
  Span.holds (by decide +kernel)

theorem rangeMinor7590 : Holds checkMinor 7590 7622 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor7590 sectionMinor7592) (Holds.concat sectionMinor7594 sectionMinor7596)) (Holds.concat (Holds.concat sectionMinor7598 sectionMinor7600) (Holds.concat sectionMinor7602 sectionMinor7604))) (Holds.concat (Holds.concat (Holds.concat sectionMinor7606 sectionMinor7608) (Holds.concat sectionMinor7610 sectionMinor7612)) (Holds.concat (Holds.concat sectionMinor7614 sectionMinor7616) (Holds.concat sectionMinor7618 sectionMinor7620))))

end Sic4.Anchor.Replay.Roots

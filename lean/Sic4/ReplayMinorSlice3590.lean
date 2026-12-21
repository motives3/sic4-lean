import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor3590 : Holds checkMinor 3590 3592 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3592 : Holds checkMinor 3592 3594 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3594 : Holds checkMinor 3594 3596 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3596 : Holds checkMinor 3596 3598 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3598 : Holds checkMinor 3598 3600 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3600 : Holds checkMinor 3600 3602 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3602 : Holds checkMinor 3602 3604 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3604 : Holds checkMinor 3604 3606 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3606 : Holds checkMinor 3606 3608 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3608 : Holds checkMinor 3608 3610 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3610 : Holds checkMinor 3610 3612 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3612 : Holds checkMinor 3612 3614 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3614 : Holds checkMinor 3614 3616 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3616 : Holds checkMinor 3616 3618 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3618 : Holds checkMinor 3618 3620 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3620 : Holds checkMinor 3620 3622 :=
  Span.holds (by decide +kernel)

theorem rangeMinor3590 : Holds checkMinor 3590 3622 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor3590 sectionMinor3592) (Holds.concat sectionMinor3594 sectionMinor3596)) (Holds.concat (Holds.concat sectionMinor3598 sectionMinor3600) (Holds.concat sectionMinor3602 sectionMinor3604))) (Holds.concat (Holds.concat (Holds.concat sectionMinor3606 sectionMinor3608) (Holds.concat sectionMinor3610 sectionMinor3612)) (Holds.concat (Holds.concat sectionMinor3614 sectionMinor3616) (Holds.concat sectionMinor3618 sectionMinor3620))))

end Sic4.Anchor.Replay.Roots

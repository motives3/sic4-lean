import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor7686 : Holds checkMinor 7686 7688 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7688 : Holds checkMinor 7688 7690 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7690 : Holds checkMinor 7690 7692 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7692 : Holds checkMinor 7692 7694 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7694 : Holds checkMinor 7694 7696 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7696 : Holds checkMinor 7696 7698 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7698 : Holds checkMinor 7698 7700 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7700 : Holds checkMinor 7700 7702 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7702 : Holds checkMinor 7702 7704 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7704 : Holds checkMinor 7704 7706 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7706 : Holds checkMinor 7706 7708 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7708 : Holds checkMinor 7708 7710 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7710 : Holds checkMinor 7710 7712 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7712 : Holds checkMinor 7712 7714 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7714 : Holds checkMinor 7714 7716 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7716 : Holds checkMinor 7716 7718 :=
  Span.holds (by decide +kernel)

theorem rangeMinor7686 : Holds checkMinor 7686 7718 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor7686 sectionMinor7688) (Holds.concat sectionMinor7690 sectionMinor7692)) (Holds.concat (Holds.concat sectionMinor7694 sectionMinor7696) (Holds.concat sectionMinor7698 sectionMinor7700))) (Holds.concat (Holds.concat (Holds.concat sectionMinor7702 sectionMinor7704) (Holds.concat sectionMinor7706 sectionMinor7708)) (Holds.concat (Holds.concat sectionMinor7710 sectionMinor7712) (Holds.concat sectionMinor7714 sectionMinor7716))))

end Sic4.Anchor.Replay.Roots

import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor3686 : Holds checkMinor 3686 3688 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3688 : Holds checkMinor 3688 3690 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3690 : Holds checkMinor 3690 3692 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3692 : Holds checkMinor 3692 3694 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3694 : Holds checkMinor 3694 3696 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3696 : Holds checkMinor 3696 3698 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3698 : Holds checkMinor 3698 3700 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3700 : Holds checkMinor 3700 3702 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3702 : Holds checkMinor 3702 3704 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3704 : Holds checkMinor 3704 3706 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3706 : Holds checkMinor 3706 3708 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3708 : Holds checkMinor 3708 3710 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3710 : Holds checkMinor 3710 3712 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3712 : Holds checkMinor 3712 3714 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3714 : Holds checkMinor 3714 3716 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3716 : Holds checkMinor 3716 3718 :=
  Span.holds (by decide +kernel)

theorem rangeMinor3686 : Holds checkMinor 3686 3718 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor3686 sectionMinor3688) (Holds.concat sectionMinor3690 sectionMinor3692)) (Holds.concat (Holds.concat sectionMinor3694 sectionMinor3696) (Holds.concat sectionMinor3698 sectionMinor3700))) (Holds.concat (Holds.concat (Holds.concat sectionMinor3702 sectionMinor3704) (Holds.concat sectionMinor3706 sectionMinor3708)) (Holds.concat (Holds.concat sectionMinor3710 sectionMinor3712) (Holds.concat sectionMinor3714 sectionMinor3716))))

end Sic4.Anchor.Replay.Roots

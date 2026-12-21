import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor3782 : Holds checkMinor 3782 3784 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3784 : Holds checkMinor 3784 3786 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3786 : Holds checkMinor 3786 3788 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3788 : Holds checkMinor 3788 3790 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3790 : Holds checkMinor 3790 3792 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3792 : Holds checkMinor 3792 3794 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3794 : Holds checkMinor 3794 3796 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3796 : Holds checkMinor 3796 3798 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3798 : Holds checkMinor 3798 3800 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3800 : Holds checkMinor 3800 3802 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3802 : Holds checkMinor 3802 3804 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3804 : Holds checkMinor 3804 3806 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3806 : Holds checkMinor 3806 3808 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3808 : Holds checkMinor 3808 3810 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3810 : Holds checkMinor 3810 3812 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3812 : Holds checkMinor 3812 3814 :=
  Span.holds (by decide +kernel)

theorem rangeMinor3782 : Holds checkMinor 3782 3814 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor3782 sectionMinor3784) (Holds.concat sectionMinor3786 sectionMinor3788)) (Holds.concat (Holds.concat sectionMinor3790 sectionMinor3792) (Holds.concat sectionMinor3794 sectionMinor3796))) (Holds.concat (Holds.concat (Holds.concat sectionMinor3798 sectionMinor3800) (Holds.concat sectionMinor3802 sectionMinor3804)) (Holds.concat (Holds.concat sectionMinor3806 sectionMinor3808) (Holds.concat sectionMinor3810 sectionMinor3812))))

end Sic4.Anchor.Replay.Roots

import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor3750 : Holds checkMinor 3750 3752 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3752 : Holds checkMinor 3752 3754 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3754 : Holds checkMinor 3754 3756 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3756 : Holds checkMinor 3756 3758 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3758 : Holds checkMinor 3758 3760 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3760 : Holds checkMinor 3760 3762 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3762 : Holds checkMinor 3762 3764 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3764 : Holds checkMinor 3764 3766 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3766 : Holds checkMinor 3766 3768 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3768 : Holds checkMinor 3768 3770 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3770 : Holds checkMinor 3770 3772 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3772 : Holds checkMinor 3772 3774 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3774 : Holds checkMinor 3774 3776 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3776 : Holds checkMinor 3776 3778 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3778 : Holds checkMinor 3778 3780 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3780 : Holds checkMinor 3780 3782 :=
  Span.holds (by decide +kernel)

theorem rangeMinor3750 : Holds checkMinor 3750 3782 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor3750 sectionMinor3752) (Holds.concat sectionMinor3754 sectionMinor3756)) (Holds.concat (Holds.concat sectionMinor3758 sectionMinor3760) (Holds.concat sectionMinor3762 sectionMinor3764))) (Holds.concat (Holds.concat (Holds.concat sectionMinor3766 sectionMinor3768) (Holds.concat sectionMinor3770 sectionMinor3772)) (Holds.concat (Holds.concat sectionMinor3774 sectionMinor3776) (Holds.concat sectionMinor3778 sectionMinor3780))))

end Sic4.Anchor.Replay.Roots

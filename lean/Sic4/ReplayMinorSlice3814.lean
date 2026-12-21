import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor3814 : Holds checkMinor 3814 3816 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3816 : Holds checkMinor 3816 3818 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3818 : Holds checkMinor 3818 3820 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3820 : Holds checkMinor 3820 3822 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3822 : Holds checkMinor 3822 3824 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3824 : Holds checkMinor 3824 3826 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3826 : Holds checkMinor 3826 3828 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3828 : Holds checkMinor 3828 3830 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3830 : Holds checkMinor 3830 3832 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3832 : Holds checkMinor 3832 3834 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3834 : Holds checkMinor 3834 3836 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3836 : Holds checkMinor 3836 3838 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3838 : Holds checkMinor 3838 3840 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3840 : Holds checkMinor 3840 3842 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3842 : Holds checkMinor 3842 3844 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3844 : Holds checkMinor 3844 3846 :=
  Span.holds (by decide +kernel)

theorem rangeMinor3814 : Holds checkMinor 3814 3846 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor3814 sectionMinor3816) (Holds.concat sectionMinor3818 sectionMinor3820)) (Holds.concat (Holds.concat sectionMinor3822 sectionMinor3824) (Holds.concat sectionMinor3826 sectionMinor3828))) (Holds.concat (Holds.concat (Holds.concat sectionMinor3830 sectionMinor3832) (Holds.concat sectionMinor3834 sectionMinor3836)) (Holds.concat (Holds.concat sectionMinor3838 sectionMinor3840) (Holds.concat sectionMinor3842 sectionMinor3844))))

end Sic4.Anchor.Replay.Roots

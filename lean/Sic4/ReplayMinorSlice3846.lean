import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor3846 : Holds checkMinor 3846 3848 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3848 : Holds checkMinor 3848 3850 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3850 : Holds checkMinor 3850 3852 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3852 : Holds checkMinor 3852 3854 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3854 : Holds checkMinor 3854 3856 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3856 : Holds checkMinor 3856 3858 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3858 : Holds checkMinor 3858 3860 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3860 : Holds checkMinor 3860 3862 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3862 : Holds checkMinor 3862 3864 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3864 : Holds checkMinor 3864 3866 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3866 : Holds checkMinor 3866 3868 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3868 : Holds checkMinor 3868 3870 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3870 : Holds checkMinor 3870 3872 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3872 : Holds checkMinor 3872 3874 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3874 : Holds checkMinor 3874 3876 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3876 : Holds checkMinor 3876 3878 :=
  Span.holds (by decide +kernel)

theorem rangeMinor3846 : Holds checkMinor 3846 3878 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor3846 sectionMinor3848) (Holds.concat sectionMinor3850 sectionMinor3852)) (Holds.concat (Holds.concat sectionMinor3854 sectionMinor3856) (Holds.concat sectionMinor3858 sectionMinor3860))) (Holds.concat (Holds.concat (Holds.concat sectionMinor3862 sectionMinor3864) (Holds.concat sectionMinor3866 sectionMinor3868)) (Holds.concat (Holds.concat sectionMinor3870 sectionMinor3872) (Holds.concat sectionMinor3874 sectionMinor3876))))

end Sic4.Anchor.Replay.Roots

import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor7846 : Holds checkMinor 7846 7848 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7848 : Holds checkMinor 7848 7850 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7850 : Holds checkMinor 7850 7852 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7852 : Holds checkMinor 7852 7854 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7854 : Holds checkMinor 7854 7856 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7856 : Holds checkMinor 7856 7858 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7858 : Holds checkMinor 7858 7860 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7860 : Holds checkMinor 7860 7862 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7862 : Holds checkMinor 7862 7864 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7864 : Holds checkMinor 7864 7866 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7866 : Holds checkMinor 7866 7868 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7868 : Holds checkMinor 7868 7870 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7870 : Holds checkMinor 7870 7872 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7872 : Holds checkMinor 7872 7874 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7874 : Holds checkMinor 7874 7876 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7876 : Holds checkMinor 7876 7878 :=
  Span.holds (by decide +kernel)

theorem rangeMinor7846 : Holds checkMinor 7846 7878 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor7846 sectionMinor7848) (Holds.concat sectionMinor7850 sectionMinor7852)) (Holds.concat (Holds.concat sectionMinor7854 sectionMinor7856) (Holds.concat sectionMinor7858 sectionMinor7860))) (Holds.concat (Holds.concat (Holds.concat sectionMinor7862 sectionMinor7864) (Holds.concat sectionMinor7866 sectionMinor7868)) (Holds.concat (Holds.concat sectionMinor7870 sectionMinor7872) (Holds.concat sectionMinor7874 sectionMinor7876))))

end Sic4.Anchor.Replay.Roots

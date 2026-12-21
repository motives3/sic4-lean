import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor3878 : Holds checkMinor 3878 3880 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3880 : Holds checkMinor 3880 3882 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3882 : Holds checkMinor 3882 3884 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3884 : Holds checkMinor 3884 3886 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3886 : Holds checkMinor 3886 3888 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3888 : Holds checkMinor 3888 3890 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3890 : Holds checkMinor 3890 3892 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3892 : Holds checkMinor 3892 3894 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3894 : Holds checkMinor 3894 3896 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3896 : Holds checkMinor 3896 3898 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3898 : Holds checkMinor 3898 3900 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3900 : Holds checkMinor 3900 3902 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3902 : Holds checkMinor 3902 3904 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3904 : Holds checkMinor 3904 3906 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3906 : Holds checkMinor 3906 3908 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3908 : Holds checkMinor 3908 3910 :=
  Span.holds (by decide +kernel)

theorem rangeMinor3878 : Holds checkMinor 3878 3910 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor3878 sectionMinor3880) (Holds.concat sectionMinor3882 sectionMinor3884)) (Holds.concat (Holds.concat sectionMinor3886 sectionMinor3888) (Holds.concat sectionMinor3890 sectionMinor3892))) (Holds.concat (Holds.concat (Holds.concat sectionMinor3894 sectionMinor3896) (Holds.concat sectionMinor3898 sectionMinor3900)) (Holds.concat (Holds.concat sectionMinor3902 sectionMinor3904) (Holds.concat sectionMinor3906 sectionMinor3908))))

end Sic4.Anchor.Replay.Roots

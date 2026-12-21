import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor7878 : Holds checkMinor 7878 7880 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7880 : Holds checkMinor 7880 7882 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7882 : Holds checkMinor 7882 7884 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7884 : Holds checkMinor 7884 7886 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7886 : Holds checkMinor 7886 7888 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7888 : Holds checkMinor 7888 7890 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7890 : Holds checkMinor 7890 7892 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7892 : Holds checkMinor 7892 7894 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7894 : Holds checkMinor 7894 7896 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7896 : Holds checkMinor 7896 7898 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7898 : Holds checkMinor 7898 7900 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7900 : Holds checkMinor 7900 7902 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7902 : Holds checkMinor 7902 7904 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7904 : Holds checkMinor 7904 7906 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7906 : Holds checkMinor 7906 7908 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7908 : Holds checkMinor 7908 7910 :=
  Span.holds (by decide +kernel)

theorem rangeMinor7878 : Holds checkMinor 7878 7910 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor7878 sectionMinor7880) (Holds.concat sectionMinor7882 sectionMinor7884)) (Holds.concat (Holds.concat sectionMinor7886 sectionMinor7888) (Holds.concat sectionMinor7890 sectionMinor7892))) (Holds.concat (Holds.concat (Holds.concat sectionMinor7894 sectionMinor7896) (Holds.concat sectionMinor7898 sectionMinor7900)) (Holds.concat (Holds.concat sectionMinor7902 sectionMinor7904) (Holds.concat sectionMinor7906 sectionMinor7908))))

end Sic4.Anchor.Replay.Roots

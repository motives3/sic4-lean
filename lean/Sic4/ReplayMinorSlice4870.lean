import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor4870 : Holds checkMinor 4870 4872 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4872 : Holds checkMinor 4872 4874 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4874 : Holds checkMinor 4874 4876 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4876 : Holds checkMinor 4876 4878 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4878 : Holds checkMinor 4878 4880 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4880 : Holds checkMinor 4880 4882 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4882 : Holds checkMinor 4882 4884 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4884 : Holds checkMinor 4884 4886 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4886 : Holds checkMinor 4886 4888 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4888 : Holds checkMinor 4888 4890 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4890 : Holds checkMinor 4890 4892 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4892 : Holds checkMinor 4892 4894 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4894 : Holds checkMinor 4894 4896 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4896 : Holds checkMinor 4896 4898 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4898 : Holds checkMinor 4898 4900 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4900 : Holds checkMinor 4900 4902 :=
  Span.holds (by decide +kernel)

theorem rangeMinor4870 : Holds checkMinor 4870 4902 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor4870 sectionMinor4872) (Holds.concat sectionMinor4874 sectionMinor4876)) (Holds.concat (Holds.concat sectionMinor4878 sectionMinor4880) (Holds.concat sectionMinor4882 sectionMinor4884))) (Holds.concat (Holds.concat (Holds.concat sectionMinor4886 sectionMinor4888) (Holds.concat sectionMinor4890 sectionMinor4892)) (Holds.concat (Holds.concat sectionMinor4894 sectionMinor4896) (Holds.concat sectionMinor4898 sectionMinor4900))))

end Sic4.Anchor.Replay.Roots

import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor4902 : Holds checkMinor 4902 4904 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4904 : Holds checkMinor 4904 4906 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4906 : Holds checkMinor 4906 4908 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4908 : Holds checkMinor 4908 4910 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4910 : Holds checkMinor 4910 4912 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4912 : Holds checkMinor 4912 4914 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4914 : Holds checkMinor 4914 4916 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4916 : Holds checkMinor 4916 4918 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4918 : Holds checkMinor 4918 4920 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4920 : Holds checkMinor 4920 4922 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4922 : Holds checkMinor 4922 4924 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4924 : Holds checkMinor 4924 4926 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4926 : Holds checkMinor 4926 4928 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4928 : Holds checkMinor 4928 4930 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4930 : Holds checkMinor 4930 4932 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4932 : Holds checkMinor 4932 4934 :=
  Span.holds (by decide +kernel)

theorem rangeMinor4902 : Holds checkMinor 4902 4934 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor4902 sectionMinor4904) (Holds.concat sectionMinor4906 sectionMinor4908)) (Holds.concat (Holds.concat sectionMinor4910 sectionMinor4912) (Holds.concat sectionMinor4914 sectionMinor4916))) (Holds.concat (Holds.concat (Holds.concat sectionMinor4918 sectionMinor4920) (Holds.concat sectionMinor4922 sectionMinor4924)) (Holds.concat (Holds.concat sectionMinor4926 sectionMinor4928) (Holds.concat sectionMinor4930 sectionMinor4932))))

end Sic4.Anchor.Replay.Roots

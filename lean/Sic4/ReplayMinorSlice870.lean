import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor870 : Holds checkMinor 870 872 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor872 : Holds checkMinor 872 874 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor874 : Holds checkMinor 874 876 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor876 : Holds checkMinor 876 878 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor878 : Holds checkMinor 878 880 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor880 : Holds checkMinor 880 882 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor882 : Holds checkMinor 882 884 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor884 : Holds checkMinor 884 886 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor886 : Holds checkMinor 886 888 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor888 : Holds checkMinor 888 890 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor890 : Holds checkMinor 890 892 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor892 : Holds checkMinor 892 894 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor894 : Holds checkMinor 894 896 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor896 : Holds checkMinor 896 898 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor898 : Holds checkMinor 898 900 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor900 : Holds checkMinor 900 902 :=
  Span.holds (by decide +kernel)

theorem rangeMinor870 : Holds checkMinor 870 902 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor870 sectionMinor872) (Holds.concat sectionMinor874 sectionMinor876)) (Holds.concat (Holds.concat sectionMinor878 sectionMinor880) (Holds.concat sectionMinor882 sectionMinor884))) (Holds.concat (Holds.concat (Holds.concat sectionMinor886 sectionMinor888) (Holds.concat sectionMinor890 sectionMinor892)) (Holds.concat (Holds.concat sectionMinor894 sectionMinor896) (Holds.concat sectionMinor898 sectionMinor900))))

end Sic4.Anchor.Replay.Roots

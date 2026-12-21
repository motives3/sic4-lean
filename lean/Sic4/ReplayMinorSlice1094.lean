import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor1094 : Holds checkMinor 1094 1096 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1096 : Holds checkMinor 1096 1098 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1098 : Holds checkMinor 1098 1100 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1100 : Holds checkMinor 1100 1102 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1102 : Holds checkMinor 1102 1104 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1104 : Holds checkMinor 1104 1106 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1106 : Holds checkMinor 1106 1108 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1108 : Holds checkMinor 1108 1110 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1110 : Holds checkMinor 1110 1112 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1112 : Holds checkMinor 1112 1114 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1114 : Holds checkMinor 1114 1116 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1116 : Holds checkMinor 1116 1118 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1118 : Holds checkMinor 1118 1120 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1120 : Holds checkMinor 1120 1122 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1122 : Holds checkMinor 1122 1124 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1124 : Holds checkMinor 1124 1126 :=
  Span.holds (by decide +kernel)

theorem rangeMinor1094 : Holds checkMinor 1094 1126 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor1094 sectionMinor1096) (Holds.concat sectionMinor1098 sectionMinor1100)) (Holds.concat (Holds.concat sectionMinor1102 sectionMinor1104) (Holds.concat sectionMinor1106 sectionMinor1108))) (Holds.concat (Holds.concat (Holds.concat sectionMinor1110 sectionMinor1112) (Holds.concat sectionMinor1114 sectionMinor1116)) (Holds.concat (Holds.concat sectionMinor1118 sectionMinor1120) (Holds.concat sectionMinor1122 sectionMinor1124))))

end Sic4.Anchor.Replay.Roots

import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor1126 : Holds checkMinor 1126 1128 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1128 : Holds checkMinor 1128 1130 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1130 : Holds checkMinor 1130 1132 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1132 : Holds checkMinor 1132 1134 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1134 : Holds checkMinor 1134 1136 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1136 : Holds checkMinor 1136 1138 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1138 : Holds checkMinor 1138 1140 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1140 : Holds checkMinor 1140 1142 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1142 : Holds checkMinor 1142 1144 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1144 : Holds checkMinor 1144 1146 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1146 : Holds checkMinor 1146 1148 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1148 : Holds checkMinor 1148 1150 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1150 : Holds checkMinor 1150 1152 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1152 : Holds checkMinor 1152 1154 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1154 : Holds checkMinor 1154 1156 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1156 : Holds checkMinor 1156 1158 :=
  Span.holds (by decide +kernel)

theorem rangeMinor1126 : Holds checkMinor 1126 1158 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor1126 sectionMinor1128) (Holds.concat sectionMinor1130 sectionMinor1132)) (Holds.concat (Holds.concat sectionMinor1134 sectionMinor1136) (Holds.concat sectionMinor1138 sectionMinor1140))) (Holds.concat (Holds.concat (Holds.concat sectionMinor1142 sectionMinor1144) (Holds.concat sectionMinor1146 sectionMinor1148)) (Holds.concat (Holds.concat sectionMinor1150 sectionMinor1152) (Holds.concat sectionMinor1154 sectionMinor1156))))

end Sic4.Anchor.Replay.Roots

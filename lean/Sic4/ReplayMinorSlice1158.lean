import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor1158 : Holds checkMinor 1158 1160 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1160 : Holds checkMinor 1160 1162 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1162 : Holds checkMinor 1162 1164 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1164 : Holds checkMinor 1164 1166 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1166 : Holds checkMinor 1166 1168 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1168 : Holds checkMinor 1168 1170 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1170 : Holds checkMinor 1170 1172 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1172 : Holds checkMinor 1172 1174 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1174 : Holds checkMinor 1174 1176 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1176 : Holds checkMinor 1176 1178 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1178 : Holds checkMinor 1178 1180 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1180 : Holds checkMinor 1180 1182 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1182 : Holds checkMinor 1182 1184 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1184 : Holds checkMinor 1184 1186 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1186 : Holds checkMinor 1186 1188 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1188 : Holds checkMinor 1188 1190 :=
  Span.holds (by decide +kernel)

theorem rangeMinor1158 : Holds checkMinor 1158 1190 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor1158 sectionMinor1160) (Holds.concat sectionMinor1162 sectionMinor1164)) (Holds.concat (Holds.concat sectionMinor1166 sectionMinor1168) (Holds.concat sectionMinor1170 sectionMinor1172))) (Holds.concat (Holds.concat (Holds.concat sectionMinor1174 sectionMinor1176) (Holds.concat sectionMinor1178 sectionMinor1180)) (Holds.concat (Holds.concat sectionMinor1182 sectionMinor1184) (Holds.concat sectionMinor1186 sectionMinor1188))))

end Sic4.Anchor.Replay.Roots

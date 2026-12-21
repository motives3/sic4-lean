import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor1190 : Holds checkMinor 1190 1192 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1192 : Holds checkMinor 1192 1194 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1194 : Holds checkMinor 1194 1196 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1196 : Holds checkMinor 1196 1198 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1198 : Holds checkMinor 1198 1200 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1200 : Holds checkMinor 1200 1202 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1202 : Holds checkMinor 1202 1204 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1204 : Holds checkMinor 1204 1206 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1206 : Holds checkMinor 1206 1208 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1208 : Holds checkMinor 1208 1210 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1210 : Holds checkMinor 1210 1212 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1212 : Holds checkMinor 1212 1214 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1214 : Holds checkMinor 1214 1216 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1216 : Holds checkMinor 1216 1218 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1218 : Holds checkMinor 1218 1220 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1220 : Holds checkMinor 1220 1222 :=
  Span.holds (by decide +kernel)

theorem rangeMinor1190 : Holds checkMinor 1190 1222 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor1190 sectionMinor1192) (Holds.concat sectionMinor1194 sectionMinor1196)) (Holds.concat (Holds.concat sectionMinor1198 sectionMinor1200) (Holds.concat sectionMinor1202 sectionMinor1204))) (Holds.concat (Holds.concat (Holds.concat sectionMinor1206 sectionMinor1208) (Holds.concat sectionMinor1210 sectionMinor1212)) (Holds.concat (Holds.concat sectionMinor1214 sectionMinor1216) (Holds.concat sectionMinor1218 sectionMinor1220))))

end Sic4.Anchor.Replay.Roots

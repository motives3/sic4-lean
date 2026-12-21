import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor1222 : Holds checkMinor 1222 1224 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1224 : Holds checkMinor 1224 1226 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1226 : Holds checkMinor 1226 1228 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1228 : Holds checkMinor 1228 1230 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1230 : Holds checkMinor 1230 1232 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1232 : Holds checkMinor 1232 1234 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1234 : Holds checkMinor 1234 1236 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1236 : Holds checkMinor 1236 1238 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1238 : Holds checkMinor 1238 1240 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1240 : Holds checkMinor 1240 1242 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1242 : Holds checkMinor 1242 1244 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1244 : Holds checkMinor 1244 1246 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1246 : Holds checkMinor 1246 1248 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1248 : Holds checkMinor 1248 1250 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1250 : Holds checkMinor 1250 1252 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1252 : Holds checkMinor 1252 1254 :=
  Span.holds (by decide +kernel)

theorem rangeMinor1222 : Holds checkMinor 1222 1254 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor1222 sectionMinor1224) (Holds.concat sectionMinor1226 sectionMinor1228)) (Holds.concat (Holds.concat sectionMinor1230 sectionMinor1232) (Holds.concat sectionMinor1234 sectionMinor1236))) (Holds.concat (Holds.concat (Holds.concat sectionMinor1238 sectionMinor1240) (Holds.concat sectionMinor1242 sectionMinor1244)) (Holds.concat (Holds.concat sectionMinor1246 sectionMinor1248) (Holds.concat sectionMinor1250 sectionMinor1252))))

end Sic4.Anchor.Replay.Roots

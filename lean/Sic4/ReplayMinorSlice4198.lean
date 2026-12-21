import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor4198 : Holds checkMinor 4198 4200 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4200 : Holds checkMinor 4200 4202 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4202 : Holds checkMinor 4202 4204 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4204 : Holds checkMinor 4204 4206 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4206 : Holds checkMinor 4206 4208 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4208 : Holds checkMinor 4208 4210 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4210 : Holds checkMinor 4210 4212 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4212 : Holds checkMinor 4212 4214 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4214 : Holds checkMinor 4214 4216 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4216 : Holds checkMinor 4216 4218 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4218 : Holds checkMinor 4218 4220 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4220 : Holds checkMinor 4220 4222 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4222 : Holds checkMinor 4222 4224 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4224 : Holds checkMinor 4224 4226 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4226 : Holds checkMinor 4226 4228 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4228 : Holds checkMinor 4228 4230 :=
  Span.holds (by decide +kernel)

theorem rangeMinor4198 : Holds checkMinor 4198 4230 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor4198 sectionMinor4200) (Holds.concat sectionMinor4202 sectionMinor4204)) (Holds.concat (Holds.concat sectionMinor4206 sectionMinor4208) (Holds.concat sectionMinor4210 sectionMinor4212))) (Holds.concat (Holds.concat (Holds.concat sectionMinor4214 sectionMinor4216) (Holds.concat sectionMinor4218 sectionMinor4220)) (Holds.concat (Holds.concat sectionMinor4222 sectionMinor4224) (Holds.concat sectionMinor4226 sectionMinor4228))))

end Sic4.Anchor.Replay.Roots

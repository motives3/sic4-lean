import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor4262 : Holds checkMinor 4262 4264 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4264 : Holds checkMinor 4264 4266 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4266 : Holds checkMinor 4266 4268 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4268 : Holds checkMinor 4268 4270 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4270 : Holds checkMinor 4270 4272 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4272 : Holds checkMinor 4272 4274 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4274 : Holds checkMinor 4274 4276 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4276 : Holds checkMinor 4276 4278 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4278 : Holds checkMinor 4278 4280 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4280 : Holds checkMinor 4280 4282 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4282 : Holds checkMinor 4282 4284 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4284 : Holds checkMinor 4284 4286 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4286 : Holds checkMinor 4286 4288 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4288 : Holds checkMinor 4288 4290 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4290 : Holds checkMinor 4290 4292 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4292 : Holds checkMinor 4292 4294 :=
  Span.holds (by decide +kernel)

theorem rangeMinor4262 : Holds checkMinor 4262 4294 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor4262 sectionMinor4264) (Holds.concat sectionMinor4266 sectionMinor4268)) (Holds.concat (Holds.concat sectionMinor4270 sectionMinor4272) (Holds.concat sectionMinor4274 sectionMinor4276))) (Holds.concat (Holds.concat (Holds.concat sectionMinor4278 sectionMinor4280) (Holds.concat sectionMinor4282 sectionMinor4284)) (Holds.concat (Holds.concat sectionMinor4286 sectionMinor4288) (Holds.concat sectionMinor4290 sectionMinor4292))))

end Sic4.Anchor.Replay.Roots

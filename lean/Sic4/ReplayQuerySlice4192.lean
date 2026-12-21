import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionQuery4192 : Holds checkQuery 4192 4208 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery4208 : Holds checkQuery 4208 4224 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery4224 : Holds checkQuery 4224 4240 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery4240 : Holds checkQuery 4240 4256 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery4256 : Holds checkQuery 4256 4272 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery4272 : Holds checkQuery 4272 4288 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery4288 : Holds checkQuery 4288 4304 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery4304 : Holds checkQuery 4304 4320 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery4320 : Holds checkQuery 4320 4336 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery4336 : Holds checkQuery 4336 4352 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery4352 : Holds checkQuery 4352 4368 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery4368 : Holds checkQuery 4368 4384 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery4384 : Holds checkQuery 4384 4400 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery4400 : Holds checkQuery 4400 4416 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery4416 : Holds checkQuery 4416 4432 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery4432 : Holds checkQuery 4432 4448 :=
  Span.holds (by decide +kernel)

theorem rangeQuery4192 : Holds checkQuery 4192 4448 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionQuery4192 sectionQuery4208) (Holds.concat sectionQuery4224 sectionQuery4240)) (Holds.concat (Holds.concat sectionQuery4256 sectionQuery4272) (Holds.concat sectionQuery4288 sectionQuery4304))) (Holds.concat (Holds.concat (Holds.concat sectionQuery4320 sectionQuery4336) (Holds.concat sectionQuery4352 sectionQuery4368)) (Holds.concat (Holds.concat sectionQuery4384 sectionQuery4400) (Holds.concat sectionQuery4416 sectionQuery4432))))

end Sic4.Anchor.Replay.Roots

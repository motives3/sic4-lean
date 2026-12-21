import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor4390 : Holds checkMinor 4390 4392 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4392 : Holds checkMinor 4392 4394 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4394 : Holds checkMinor 4394 4396 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4396 : Holds checkMinor 4396 4398 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4398 : Holds checkMinor 4398 4400 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4400 : Holds checkMinor 4400 4402 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4402 : Holds checkMinor 4402 4404 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4404 : Holds checkMinor 4404 4406 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4406 : Holds checkMinor 4406 4408 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4408 : Holds checkMinor 4408 4410 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4410 : Holds checkMinor 4410 4412 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4412 : Holds checkMinor 4412 4414 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4414 : Holds checkMinor 4414 4416 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4416 : Holds checkMinor 4416 4418 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4418 : Holds checkMinor 4418 4420 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4420 : Holds checkMinor 4420 4422 :=
  Span.holds (by decide +kernel)

theorem rangeMinor4390 : Holds checkMinor 4390 4422 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor4390 sectionMinor4392) (Holds.concat sectionMinor4394 sectionMinor4396)) (Holds.concat (Holds.concat sectionMinor4398 sectionMinor4400) (Holds.concat sectionMinor4402 sectionMinor4404))) (Holds.concat (Holds.concat (Holds.concat sectionMinor4406 sectionMinor4408) (Holds.concat sectionMinor4410 sectionMinor4412)) (Holds.concat (Holds.concat sectionMinor4414 sectionMinor4416) (Holds.concat sectionMinor4418 sectionMinor4420))))

end Sic4.Anchor.Replay.Roots

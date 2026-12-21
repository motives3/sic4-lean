import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor390 : Holds checkMinor 390 392 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor392 : Holds checkMinor 392 394 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor394 : Holds checkMinor 394 396 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor396 : Holds checkMinor 396 398 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor398 : Holds checkMinor 398 400 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor400 : Holds checkMinor 400 402 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor402 : Holds checkMinor 402 404 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor404 : Holds checkMinor 404 406 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor406 : Holds checkMinor 406 408 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor408 : Holds checkMinor 408 410 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor410 : Holds checkMinor 410 412 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor412 : Holds checkMinor 412 414 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor414 : Holds checkMinor 414 416 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor416 : Holds checkMinor 416 418 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor418 : Holds checkMinor 418 420 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor420 : Holds checkMinor 420 422 :=
  Span.holds (by decide +kernel)

theorem rangeMinor390 : Holds checkMinor 390 422 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor390 sectionMinor392) (Holds.concat sectionMinor394 sectionMinor396)) (Holds.concat (Holds.concat sectionMinor398 sectionMinor400) (Holds.concat sectionMinor402 sectionMinor404))) (Holds.concat (Holds.concat (Holds.concat sectionMinor406 sectionMinor408) (Holds.concat sectionMinor410 sectionMinor412)) (Holds.concat (Holds.concat sectionMinor414 sectionMinor416) (Holds.concat sectionMinor418 sectionMinor420))))

end Sic4.Anchor.Replay.Roots

import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionQuery352 : Holds checkQuery 352 368 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery368 : Holds checkQuery 368 384 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery384 : Holds checkQuery 384 400 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery400 : Holds checkQuery 400 416 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery416 : Holds checkQuery 416 432 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery432 : Holds checkQuery 432 448 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery448 : Holds checkQuery 448 464 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery464 : Holds checkQuery 464 480 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery480 : Holds checkQuery 480 496 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery496 : Holds checkQuery 496 512 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery512 : Holds checkQuery 512 528 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery528 : Holds checkQuery 528 544 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery544 : Holds checkQuery 544 560 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery560 : Holds checkQuery 560 576 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery576 : Holds checkQuery 576 592 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery592 : Holds checkQuery 592 608 :=
  Span.holds (by decide +kernel)

theorem rangeQuery352 : Holds checkQuery 352 608 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionQuery352 sectionQuery368) (Holds.concat sectionQuery384 sectionQuery400)) (Holds.concat (Holds.concat sectionQuery416 sectionQuery432) (Holds.concat sectionQuery448 sectionQuery464))) (Holds.concat (Holds.concat (Holds.concat sectionQuery480 sectionQuery496) (Holds.concat sectionQuery512 sectionQuery528)) (Holds.concat (Holds.concat sectionQuery544 sectionQuery560) (Holds.concat sectionQuery576 sectionQuery592))))

end Sic4.Anchor.Replay.Roots

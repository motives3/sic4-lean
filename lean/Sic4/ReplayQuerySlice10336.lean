import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionQuery10336 : Holds checkQuery 10336 10352 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery10352 : Holds checkQuery 10352 10368 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery10368 : Holds checkQuery 10368 10384 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery10384 : Holds checkQuery 10384 10400 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery10400 : Holds checkQuery 10400 10416 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery10416 : Holds checkQuery 10416 10432 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery10432 : Holds checkQuery 10432 10448 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery10448 : Holds checkQuery 10448 10464 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery10464 : Holds checkQuery 10464 10480 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery10480 : Holds checkQuery 10480 10496 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery10496 : Holds checkQuery 10496 10512 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery10512 : Holds checkQuery 10512 10528 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery10528 : Holds checkQuery 10528 10544 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery10544 : Holds checkQuery 10544 10560 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery10560 : Holds checkQuery 10560 10576 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery10576 : Holds checkQuery 10576 10592 :=
  Span.holds (by decide +kernel)

theorem rangeQuery10336 : Holds checkQuery 10336 10592 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionQuery10336 sectionQuery10352) (Holds.concat sectionQuery10368 sectionQuery10384)) (Holds.concat (Holds.concat sectionQuery10400 sectionQuery10416) (Holds.concat sectionQuery10432 sectionQuery10448))) (Holds.concat (Holds.concat (Holds.concat sectionQuery10464 sectionQuery10480) (Holds.concat sectionQuery10496 sectionQuery10512)) (Holds.concat (Holds.concat sectionQuery10528 sectionQuery10544) (Holds.concat sectionQuery10560 sectionQuery10576))))

end Sic4.Anchor.Replay.Roots

import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionQuery11360 : Holds checkQuery 11360 11376 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery11376 : Holds checkQuery 11376 11392 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery11392 : Holds checkQuery 11392 11408 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery11408 : Holds checkQuery 11408 11424 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery11424 : Holds checkQuery 11424 11440 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery11440 : Holds checkQuery 11440 11456 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery11456 : Holds checkQuery 11456 11472 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery11472 : Holds checkQuery 11472 11488 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery11488 : Holds checkQuery 11488 11504 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery11504 : Holds checkQuery 11504 11520 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery11520 : Holds checkQuery 11520 11536 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery11536 : Holds checkQuery 11536 11552 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery11552 : Holds checkQuery 11552 11568 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery11568 : Holds checkQuery 11568 11584 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery11584 : Holds checkQuery 11584 11600 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery11600 : Holds checkQuery 11600 11616 :=
  Span.holds (by decide +kernel)

theorem rangeQuery11360 : Holds checkQuery 11360 11616 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionQuery11360 sectionQuery11376) (Holds.concat sectionQuery11392 sectionQuery11408)) (Holds.concat (Holds.concat sectionQuery11424 sectionQuery11440) (Holds.concat sectionQuery11456 sectionQuery11472))) (Holds.concat (Holds.concat (Holds.concat sectionQuery11488 sectionQuery11504) (Holds.concat sectionQuery11520 sectionQuery11536)) (Holds.concat (Holds.concat sectionQuery11552 sectionQuery11568) (Holds.concat sectionQuery11584 sectionQuery11600))))

end Sic4.Anchor.Replay.Roots

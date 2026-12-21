import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor5510 : Holds checkMinor 5510 5512 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5512 : Holds checkMinor 5512 5514 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5514 : Holds checkMinor 5514 5516 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5516 : Holds checkMinor 5516 5518 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5518 : Holds checkMinor 5518 5520 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5520 : Holds checkMinor 5520 5522 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5522 : Holds checkMinor 5522 5524 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5524 : Holds checkMinor 5524 5526 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5526 : Holds checkMinor 5526 5528 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5528 : Holds checkMinor 5528 5530 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5530 : Holds checkMinor 5530 5532 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5532 : Holds checkMinor 5532 5534 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5534 : Holds checkMinor 5534 5536 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5536 : Holds checkMinor 5536 5538 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5538 : Holds checkMinor 5538 5540 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5540 : Holds checkMinor 5540 5542 :=
  Span.holds (by decide +kernel)

theorem rangeMinor5510 : Holds checkMinor 5510 5542 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor5510 sectionMinor5512) (Holds.concat sectionMinor5514 sectionMinor5516)) (Holds.concat (Holds.concat sectionMinor5518 sectionMinor5520) (Holds.concat sectionMinor5522 sectionMinor5524))) (Holds.concat (Holds.concat (Holds.concat sectionMinor5526 sectionMinor5528) (Holds.concat sectionMinor5530 sectionMinor5532)) (Holds.concat (Holds.concat sectionMinor5534 sectionMinor5536) (Holds.concat sectionMinor5538 sectionMinor5540))))

end Sic4.Anchor.Replay.Roots

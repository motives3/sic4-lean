import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionQuery3424 : Holds checkQuery 3424 3440 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery3440 : Holds checkQuery 3440 3456 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery3456 : Holds checkQuery 3456 3472 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery3472 : Holds checkQuery 3472 3488 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery3488 : Holds checkQuery 3488 3504 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery3504 : Holds checkQuery 3504 3520 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery3520 : Holds checkQuery 3520 3536 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery3536 : Holds checkQuery 3536 3552 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery3552 : Holds checkQuery 3552 3568 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery3568 : Holds checkQuery 3568 3584 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery3584 : Holds checkQuery 3584 3600 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery3600 : Holds checkQuery 3600 3616 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery3616 : Holds checkQuery 3616 3632 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery3632 : Holds checkQuery 3632 3648 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery3648 : Holds checkQuery 3648 3664 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery3664 : Holds checkQuery 3664 3680 :=
  Span.holds (by decide +kernel)

theorem rangeQuery3424 : Holds checkQuery 3424 3680 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionQuery3424 sectionQuery3440) (Holds.concat sectionQuery3456 sectionQuery3472)) (Holds.concat (Holds.concat sectionQuery3488 sectionQuery3504) (Holds.concat sectionQuery3520 sectionQuery3536))) (Holds.concat (Holds.concat (Holds.concat sectionQuery3552 sectionQuery3568) (Holds.concat sectionQuery3584 sectionQuery3600)) (Holds.concat (Holds.concat sectionQuery3616 sectionQuery3632) (Holds.concat sectionQuery3648 sectionQuery3664))))

end Sic4.Anchor.Replay.Roots

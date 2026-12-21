import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionQuery11616 : Holds checkQuery 11616 11632 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery11632 : Holds checkQuery 11632 11648 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery11648 : Holds checkQuery 11648 11664 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery11664 : Holds checkQuery 11664 11680 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery11680 : Holds checkQuery 11680 11696 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery11696 : Holds checkQuery 11696 11712 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery11712 : Holds checkQuery 11712 11728 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery11728 : Holds checkQuery 11728 11744 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery11744 : Holds checkQuery 11744 11760 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery11760 : Holds checkQuery 11760 11776 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery11776 : Holds checkQuery 11776 11792 :=
  Span.holds (by decide +kernel)

theorem rangeQuery11616 : Holds checkQuery 11616 11792 :=
  (Holds.concat (Holds.concat (Holds.concat sectionQuery11616 sectionQuery11632) (Holds.concat sectionQuery11648 (Holds.concat sectionQuery11664 sectionQuery11680))) (Holds.concat (Holds.concat sectionQuery11696 (Holds.concat sectionQuery11712 sectionQuery11728)) (Holds.concat sectionQuery11744 (Holds.concat sectionQuery11760 sectionQuery11776))))

end Sic4.Anchor.Replay.Roots

import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionQuery7520 : Holds checkQuery 7520 7536 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery7536 : Holds checkQuery 7536 7552 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery7552 : Holds checkQuery 7552 7568 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery7568 : Holds checkQuery 7568 7584 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery7584 : Holds checkQuery 7584 7600 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery7600 : Holds checkQuery 7600 7616 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery7616 : Holds checkQuery 7616 7632 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery7632 : Holds checkQuery 7632 7648 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery7648 : Holds checkQuery 7648 7664 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery7664 : Holds checkQuery 7664 7680 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery7680 : Holds checkQuery 7680 7696 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery7696 : Holds checkQuery 7696 7712 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery7712 : Holds checkQuery 7712 7728 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery7728 : Holds checkQuery 7728 7744 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery7744 : Holds checkQuery 7744 7760 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery7760 : Holds checkQuery 7760 7776 :=
  Span.holds (by decide +kernel)

theorem rangeQuery7520 : Holds checkQuery 7520 7776 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionQuery7520 sectionQuery7536) (Holds.concat sectionQuery7552 sectionQuery7568)) (Holds.concat (Holds.concat sectionQuery7584 sectionQuery7600) (Holds.concat sectionQuery7616 sectionQuery7632))) (Holds.concat (Holds.concat (Holds.concat sectionQuery7648 sectionQuery7664) (Holds.concat sectionQuery7680 sectionQuery7696)) (Holds.concat (Holds.concat sectionQuery7712 sectionQuery7728) (Holds.concat sectionQuery7744 sectionQuery7760))))

end Sic4.Anchor.Replay.Roots

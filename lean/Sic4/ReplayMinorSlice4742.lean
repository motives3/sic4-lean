import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor4742 : Holds checkMinor 4742 4744 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4744 : Holds checkMinor 4744 4746 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4746 : Holds checkMinor 4746 4748 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4748 : Holds checkMinor 4748 4750 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4750 : Holds checkMinor 4750 4752 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4752 : Holds checkMinor 4752 4754 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4754 : Holds checkMinor 4754 4756 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4756 : Holds checkMinor 4756 4758 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4758 : Holds checkMinor 4758 4760 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4760 : Holds checkMinor 4760 4762 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4762 : Holds checkMinor 4762 4764 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4764 : Holds checkMinor 4764 4766 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4766 : Holds checkMinor 4766 4768 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4768 : Holds checkMinor 4768 4770 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4770 : Holds checkMinor 4770 4772 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4772 : Holds checkMinor 4772 4774 :=
  Span.holds (by decide +kernel)

theorem rangeMinor4742 : Holds checkMinor 4742 4774 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor4742 sectionMinor4744) (Holds.concat sectionMinor4746 sectionMinor4748)) (Holds.concat (Holds.concat sectionMinor4750 sectionMinor4752) (Holds.concat sectionMinor4754 sectionMinor4756))) (Holds.concat (Holds.concat (Holds.concat sectionMinor4758 sectionMinor4760) (Holds.concat sectionMinor4762 sectionMinor4764)) (Holds.concat (Holds.concat sectionMinor4766 sectionMinor4768) (Holds.concat sectionMinor4770 sectionMinor4772))))

end Sic4.Anchor.Replay.Roots

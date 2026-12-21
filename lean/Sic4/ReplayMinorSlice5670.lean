import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor5670 : Holds checkMinor 5670 5672 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5672 : Holds checkMinor 5672 5674 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5674 : Holds checkMinor 5674 5676 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5676 : Holds checkMinor 5676 5678 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5678 : Holds checkMinor 5678 5680 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5680 : Holds checkMinor 5680 5682 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5682 : Holds checkMinor 5682 5684 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5684 : Holds checkMinor 5684 5686 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5686 : Holds checkMinor 5686 5688 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5688 : Holds checkMinor 5688 5690 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5690 : Holds checkMinor 5690 5692 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5692 : Holds checkMinor 5692 5694 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5694 : Holds checkMinor 5694 5696 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5696 : Holds checkMinor 5696 5698 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5698 : Holds checkMinor 5698 5700 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5700 : Holds checkMinor 5700 5702 :=
  Span.holds (by decide +kernel)

theorem rangeMinor5670 : Holds checkMinor 5670 5702 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor5670 sectionMinor5672) (Holds.concat sectionMinor5674 sectionMinor5676)) (Holds.concat (Holds.concat sectionMinor5678 sectionMinor5680) (Holds.concat sectionMinor5682 sectionMinor5684))) (Holds.concat (Holds.concat (Holds.concat sectionMinor5686 sectionMinor5688) (Holds.concat sectionMinor5690 sectionMinor5692)) (Holds.concat (Holds.concat sectionMinor5694 sectionMinor5696) (Holds.concat sectionMinor5698 sectionMinor5700))))

end Sic4.Anchor.Replay.Roots

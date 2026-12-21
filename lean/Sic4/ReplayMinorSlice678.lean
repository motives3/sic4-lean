import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor678 : Holds checkMinor 678 680 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor680 : Holds checkMinor 680 682 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor682 : Holds checkMinor 682 684 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor684 : Holds checkMinor 684 686 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor686 : Holds checkMinor 686 688 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor688 : Holds checkMinor 688 690 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor690 : Holds checkMinor 690 692 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor692 : Holds checkMinor 692 694 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor694 : Holds checkMinor 694 696 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor696 : Holds checkMinor 696 698 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor698 : Holds checkMinor 698 700 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor700 : Holds checkMinor 700 702 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor702 : Holds checkMinor 702 704 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor704 : Holds checkMinor 704 706 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor706 : Holds checkMinor 706 708 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor708 : Holds checkMinor 708 710 :=
  Span.holds (by decide +kernel)

theorem rangeMinor678 : Holds checkMinor 678 710 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor678 sectionMinor680) (Holds.concat sectionMinor682 sectionMinor684)) (Holds.concat (Holds.concat sectionMinor686 sectionMinor688) (Holds.concat sectionMinor690 sectionMinor692))) (Holds.concat (Holds.concat (Holds.concat sectionMinor694 sectionMinor696) (Holds.concat sectionMinor698 sectionMinor700)) (Holds.concat (Holds.concat sectionMinor702 sectionMinor704) (Holds.concat sectionMinor706 sectionMinor708))))

end Sic4.Anchor.Replay.Roots

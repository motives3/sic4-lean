import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor6662 : Holds checkMinor 6662 6664 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6664 : Holds checkMinor 6664 6666 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6666 : Holds checkMinor 6666 6668 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6668 : Holds checkMinor 6668 6670 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6670 : Holds checkMinor 6670 6672 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6672 : Holds checkMinor 6672 6674 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6674 : Holds checkMinor 6674 6676 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6676 : Holds checkMinor 6676 6678 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6678 : Holds checkMinor 6678 6680 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6680 : Holds checkMinor 6680 6682 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6682 : Holds checkMinor 6682 6684 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6684 : Holds checkMinor 6684 6686 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6686 : Holds checkMinor 6686 6688 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6688 : Holds checkMinor 6688 6690 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6690 : Holds checkMinor 6690 6692 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6692 : Holds checkMinor 6692 6694 :=
  Span.holds (by decide +kernel)

theorem rangeMinor6662 : Holds checkMinor 6662 6694 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor6662 sectionMinor6664) (Holds.concat sectionMinor6666 sectionMinor6668)) (Holds.concat (Holds.concat sectionMinor6670 sectionMinor6672) (Holds.concat sectionMinor6674 sectionMinor6676))) (Holds.concat (Holds.concat (Holds.concat sectionMinor6678 sectionMinor6680) (Holds.concat sectionMinor6682 sectionMinor6684)) (Holds.concat (Holds.concat sectionMinor6686 sectionMinor6688) (Holds.concat sectionMinor6690 sectionMinor6692))))

end Sic4.Anchor.Replay.Roots

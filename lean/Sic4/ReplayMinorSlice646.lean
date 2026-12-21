import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor646 : Holds checkMinor 646 648 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor648 : Holds checkMinor 648 650 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor650 : Holds checkMinor 650 652 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor652 : Holds checkMinor 652 654 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor654 : Holds checkMinor 654 656 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor656 : Holds checkMinor 656 658 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor658 : Holds checkMinor 658 660 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor660 : Holds checkMinor 660 662 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor662 : Holds checkMinor 662 664 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor664 : Holds checkMinor 664 666 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor666 : Holds checkMinor 666 668 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor668 : Holds checkMinor 668 670 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor670 : Holds checkMinor 670 672 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor672 : Holds checkMinor 672 674 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor674 : Holds checkMinor 674 676 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor676 : Holds checkMinor 676 678 :=
  Span.holds (by decide +kernel)

theorem rangeMinor646 : Holds checkMinor 646 678 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor646 sectionMinor648) (Holds.concat sectionMinor650 sectionMinor652)) (Holds.concat (Holds.concat sectionMinor654 sectionMinor656) (Holds.concat sectionMinor658 sectionMinor660))) (Holds.concat (Holds.concat (Holds.concat sectionMinor662 sectionMinor664) (Holds.concat sectionMinor666 sectionMinor668)) (Holds.concat (Holds.concat sectionMinor670 sectionMinor672) (Holds.concat sectionMinor674 sectionMinor676))))

end Sic4.Anchor.Replay.Roots

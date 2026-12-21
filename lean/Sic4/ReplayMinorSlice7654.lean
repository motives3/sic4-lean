import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor7654 : Holds checkMinor 7654 7656 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7656 : Holds checkMinor 7656 7658 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7658 : Holds checkMinor 7658 7660 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7660 : Holds checkMinor 7660 7662 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7662 : Holds checkMinor 7662 7664 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7664 : Holds checkMinor 7664 7666 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7666 : Holds checkMinor 7666 7668 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7668 : Holds checkMinor 7668 7670 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7670 : Holds checkMinor 7670 7672 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7672 : Holds checkMinor 7672 7674 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7674 : Holds checkMinor 7674 7676 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7676 : Holds checkMinor 7676 7678 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7678 : Holds checkMinor 7678 7680 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7680 : Holds checkMinor 7680 7682 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7682 : Holds checkMinor 7682 7684 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7684 : Holds checkMinor 7684 7686 :=
  Span.holds (by decide +kernel)

theorem rangeMinor7654 : Holds checkMinor 7654 7686 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor7654 sectionMinor7656) (Holds.concat sectionMinor7658 sectionMinor7660)) (Holds.concat (Holds.concat sectionMinor7662 sectionMinor7664) (Holds.concat sectionMinor7666 sectionMinor7668))) (Holds.concat (Holds.concat (Holds.concat sectionMinor7670 sectionMinor7672) (Holds.concat sectionMinor7674 sectionMinor7676)) (Holds.concat (Holds.concat sectionMinor7678 sectionMinor7680) (Holds.concat sectionMinor7682 sectionMinor7684))))

end Sic4.Anchor.Replay.Roots

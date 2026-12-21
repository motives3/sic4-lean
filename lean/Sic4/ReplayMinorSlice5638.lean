import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor5638 : Holds checkMinor 5638 5640 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5640 : Holds checkMinor 5640 5642 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5642 : Holds checkMinor 5642 5644 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5644 : Holds checkMinor 5644 5646 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5646 : Holds checkMinor 5646 5648 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5648 : Holds checkMinor 5648 5650 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5650 : Holds checkMinor 5650 5652 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5652 : Holds checkMinor 5652 5654 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5654 : Holds checkMinor 5654 5656 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5656 : Holds checkMinor 5656 5658 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5658 : Holds checkMinor 5658 5660 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5660 : Holds checkMinor 5660 5662 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5662 : Holds checkMinor 5662 5664 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5664 : Holds checkMinor 5664 5666 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5666 : Holds checkMinor 5666 5668 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5668 : Holds checkMinor 5668 5670 :=
  Span.holds (by decide +kernel)

theorem rangeMinor5638 : Holds checkMinor 5638 5670 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor5638 sectionMinor5640) (Holds.concat sectionMinor5642 sectionMinor5644)) (Holds.concat (Holds.concat sectionMinor5646 sectionMinor5648) (Holds.concat sectionMinor5650 sectionMinor5652))) (Holds.concat (Holds.concat (Holds.concat sectionMinor5654 sectionMinor5656) (Holds.concat sectionMinor5658 sectionMinor5660)) (Holds.concat (Holds.concat sectionMinor5662 sectionMinor5664) (Holds.concat sectionMinor5666 sectionMinor5668))))

end Sic4.Anchor.Replay.Roots

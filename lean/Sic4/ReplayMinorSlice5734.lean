import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor5734 : Holds checkMinor 5734 5736 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5736 : Holds checkMinor 5736 5738 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5738 : Holds checkMinor 5738 5740 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5740 : Holds checkMinor 5740 5742 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5742 : Holds checkMinor 5742 5744 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5744 : Holds checkMinor 5744 5746 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5746 : Holds checkMinor 5746 5748 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5748 : Holds checkMinor 5748 5750 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5750 : Holds checkMinor 5750 5752 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5752 : Holds checkMinor 5752 5754 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5754 : Holds checkMinor 5754 5756 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5756 : Holds checkMinor 5756 5758 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5758 : Holds checkMinor 5758 5760 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5760 : Holds checkMinor 5760 5762 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5762 : Holds checkMinor 5762 5764 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5764 : Holds checkMinor 5764 5766 :=
  Span.holds (by decide +kernel)

theorem rangeMinor5734 : Holds checkMinor 5734 5766 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor5734 sectionMinor5736) (Holds.concat sectionMinor5738 sectionMinor5740)) (Holds.concat (Holds.concat sectionMinor5742 sectionMinor5744) (Holds.concat sectionMinor5746 sectionMinor5748))) (Holds.concat (Holds.concat (Holds.concat sectionMinor5750 sectionMinor5752) (Holds.concat sectionMinor5754 sectionMinor5756)) (Holds.concat (Holds.concat sectionMinor5758 sectionMinor5760) (Holds.concat sectionMinor5762 sectionMinor5764))))

end Sic4.Anchor.Replay.Roots

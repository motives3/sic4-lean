import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor2758 : Holds checkMinor 2758 2760 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2760 : Holds checkMinor 2760 2762 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2762 : Holds checkMinor 2762 2764 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2764 : Holds checkMinor 2764 2766 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2766 : Holds checkMinor 2766 2768 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2768 : Holds checkMinor 2768 2770 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2770 : Holds checkMinor 2770 2772 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2772 : Holds checkMinor 2772 2774 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2774 : Holds checkMinor 2774 2776 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2776 : Holds checkMinor 2776 2778 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2778 : Holds checkMinor 2778 2780 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2780 : Holds checkMinor 2780 2782 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2782 : Holds checkMinor 2782 2784 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2784 : Holds checkMinor 2784 2786 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2786 : Holds checkMinor 2786 2788 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2788 : Holds checkMinor 2788 2790 :=
  Span.holds (by decide +kernel)

theorem rangeMinor2758 : Holds checkMinor 2758 2790 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor2758 sectionMinor2760) (Holds.concat sectionMinor2762 sectionMinor2764)) (Holds.concat (Holds.concat sectionMinor2766 sectionMinor2768) (Holds.concat sectionMinor2770 sectionMinor2772))) (Holds.concat (Holds.concat (Holds.concat sectionMinor2774 sectionMinor2776) (Holds.concat sectionMinor2778 sectionMinor2780)) (Holds.concat (Holds.concat sectionMinor2782 sectionMinor2784) (Holds.concat sectionMinor2786 sectionMinor2788))))

end Sic4.Anchor.Replay.Roots

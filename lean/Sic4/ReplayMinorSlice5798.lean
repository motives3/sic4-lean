import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor5798 : Holds checkMinor 5798 5800 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5800 : Holds checkMinor 5800 5802 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5802 : Holds checkMinor 5802 5804 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5804 : Holds checkMinor 5804 5806 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5806 : Holds checkMinor 5806 5808 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5808 : Holds checkMinor 5808 5810 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5810 : Holds checkMinor 5810 5812 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5812 : Holds checkMinor 5812 5814 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5814 : Holds checkMinor 5814 5816 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5816 : Holds checkMinor 5816 5818 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5818 : Holds checkMinor 5818 5820 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5820 : Holds checkMinor 5820 5822 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5822 : Holds checkMinor 5822 5824 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5824 : Holds checkMinor 5824 5826 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5826 : Holds checkMinor 5826 5828 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5828 : Holds checkMinor 5828 5830 :=
  Span.holds (by decide +kernel)

theorem rangeMinor5798 : Holds checkMinor 5798 5830 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor5798 sectionMinor5800) (Holds.concat sectionMinor5802 sectionMinor5804)) (Holds.concat (Holds.concat sectionMinor5806 sectionMinor5808) (Holds.concat sectionMinor5810 sectionMinor5812))) (Holds.concat (Holds.concat (Holds.concat sectionMinor5814 sectionMinor5816) (Holds.concat sectionMinor5818 sectionMinor5820)) (Holds.concat (Holds.concat sectionMinor5822 sectionMinor5824) (Holds.concat sectionMinor5826 sectionMinor5828))))

end Sic4.Anchor.Replay.Roots

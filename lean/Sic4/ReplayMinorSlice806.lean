import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor806 : Holds checkMinor 806 808 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor808 : Holds checkMinor 808 810 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor810 : Holds checkMinor 810 812 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor812 : Holds checkMinor 812 814 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor814 : Holds checkMinor 814 816 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor816 : Holds checkMinor 816 818 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor818 : Holds checkMinor 818 820 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor820 : Holds checkMinor 820 822 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor822 : Holds checkMinor 822 824 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor824 : Holds checkMinor 824 826 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor826 : Holds checkMinor 826 828 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor828 : Holds checkMinor 828 830 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor830 : Holds checkMinor 830 832 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor832 : Holds checkMinor 832 834 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor834 : Holds checkMinor 834 836 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor836 : Holds checkMinor 836 838 :=
  Span.holds (by decide +kernel)

theorem rangeMinor806 : Holds checkMinor 806 838 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor806 sectionMinor808) (Holds.concat sectionMinor810 sectionMinor812)) (Holds.concat (Holds.concat sectionMinor814 sectionMinor816) (Holds.concat sectionMinor818 sectionMinor820))) (Holds.concat (Holds.concat (Holds.concat sectionMinor822 sectionMinor824) (Holds.concat sectionMinor826 sectionMinor828)) (Holds.concat (Holds.concat sectionMinor830 sectionMinor832) (Holds.concat sectionMinor834 sectionMinor836))))

end Sic4.Anchor.Replay.Roots

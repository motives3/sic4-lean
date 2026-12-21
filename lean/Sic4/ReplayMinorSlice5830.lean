import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor5830 : Holds checkMinor 5830 5832 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5832 : Holds checkMinor 5832 5834 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5834 : Holds checkMinor 5834 5836 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5836 : Holds checkMinor 5836 5838 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5838 : Holds checkMinor 5838 5840 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5840 : Holds checkMinor 5840 5842 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5842 : Holds checkMinor 5842 5844 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5844 : Holds checkMinor 5844 5846 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5846 : Holds checkMinor 5846 5848 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5848 : Holds checkMinor 5848 5850 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5850 : Holds checkMinor 5850 5852 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5852 : Holds checkMinor 5852 5854 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5854 : Holds checkMinor 5854 5856 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5856 : Holds checkMinor 5856 5858 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5858 : Holds checkMinor 5858 5860 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5860 : Holds checkMinor 5860 5862 :=
  Span.holds (by decide +kernel)

theorem rangeMinor5830 : Holds checkMinor 5830 5862 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor5830 sectionMinor5832) (Holds.concat sectionMinor5834 sectionMinor5836)) (Holds.concat (Holds.concat sectionMinor5838 sectionMinor5840) (Holds.concat sectionMinor5842 sectionMinor5844))) (Holds.concat (Holds.concat (Holds.concat sectionMinor5846 sectionMinor5848) (Holds.concat sectionMinor5850 sectionMinor5852)) (Holds.concat (Holds.concat sectionMinor5854 sectionMinor5856) (Holds.concat sectionMinor5858 sectionMinor5860))))

end Sic4.Anchor.Replay.Roots

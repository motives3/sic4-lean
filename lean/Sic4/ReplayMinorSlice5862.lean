import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor5862 : Holds checkMinor 5862 5864 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5864 : Holds checkMinor 5864 5866 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5866 : Holds checkMinor 5866 5868 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5868 : Holds checkMinor 5868 5870 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5870 : Holds checkMinor 5870 5872 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5872 : Holds checkMinor 5872 5874 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5874 : Holds checkMinor 5874 5876 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5876 : Holds checkMinor 5876 5878 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5878 : Holds checkMinor 5878 5880 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5880 : Holds checkMinor 5880 5882 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5882 : Holds checkMinor 5882 5884 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5884 : Holds checkMinor 5884 5886 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5886 : Holds checkMinor 5886 5888 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5888 : Holds checkMinor 5888 5890 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5890 : Holds checkMinor 5890 5892 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5892 : Holds checkMinor 5892 5894 :=
  Span.holds (by decide +kernel)

theorem rangeMinor5862 : Holds checkMinor 5862 5894 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor5862 sectionMinor5864) (Holds.concat sectionMinor5866 sectionMinor5868)) (Holds.concat (Holds.concat sectionMinor5870 sectionMinor5872) (Holds.concat sectionMinor5874 sectionMinor5876))) (Holds.concat (Holds.concat (Holds.concat sectionMinor5878 sectionMinor5880) (Holds.concat sectionMinor5882 sectionMinor5884)) (Holds.concat (Holds.concat sectionMinor5886 sectionMinor5888) (Holds.concat sectionMinor5890 sectionMinor5892))))

end Sic4.Anchor.Replay.Roots

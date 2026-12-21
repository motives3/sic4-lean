import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor5894 : Holds checkMinor 5894 5896 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5896 : Holds checkMinor 5896 5898 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5898 : Holds checkMinor 5898 5900 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5900 : Holds checkMinor 5900 5902 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5902 : Holds checkMinor 5902 5904 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5904 : Holds checkMinor 5904 5906 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5906 : Holds checkMinor 5906 5908 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5908 : Holds checkMinor 5908 5910 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5910 : Holds checkMinor 5910 5912 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5912 : Holds checkMinor 5912 5914 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5914 : Holds checkMinor 5914 5916 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5916 : Holds checkMinor 5916 5918 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5918 : Holds checkMinor 5918 5920 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5920 : Holds checkMinor 5920 5922 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5922 : Holds checkMinor 5922 5924 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5924 : Holds checkMinor 5924 5926 :=
  Span.holds (by decide +kernel)

theorem rangeMinor5894 : Holds checkMinor 5894 5926 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor5894 sectionMinor5896) (Holds.concat sectionMinor5898 sectionMinor5900)) (Holds.concat (Holds.concat sectionMinor5902 sectionMinor5904) (Holds.concat sectionMinor5906 sectionMinor5908))) (Holds.concat (Holds.concat (Holds.concat sectionMinor5910 sectionMinor5912) (Holds.concat sectionMinor5914 sectionMinor5916)) (Holds.concat (Holds.concat sectionMinor5918 sectionMinor5920) (Holds.concat sectionMinor5922 sectionMinor5924))))

end Sic4.Anchor.Replay.Roots

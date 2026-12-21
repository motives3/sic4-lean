import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor2854 : Holds checkMinor 2854 2856 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2856 : Holds checkMinor 2856 2858 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2858 : Holds checkMinor 2858 2860 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2860 : Holds checkMinor 2860 2862 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2862 : Holds checkMinor 2862 2864 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2864 : Holds checkMinor 2864 2866 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2866 : Holds checkMinor 2866 2868 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2868 : Holds checkMinor 2868 2870 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2870 : Holds checkMinor 2870 2872 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2872 : Holds checkMinor 2872 2874 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2874 : Holds checkMinor 2874 2876 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2876 : Holds checkMinor 2876 2878 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2878 : Holds checkMinor 2878 2880 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2880 : Holds checkMinor 2880 2882 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2882 : Holds checkMinor 2882 2884 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2884 : Holds checkMinor 2884 2886 :=
  Span.holds (by decide +kernel)

theorem rangeMinor2854 : Holds checkMinor 2854 2886 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor2854 sectionMinor2856) (Holds.concat sectionMinor2858 sectionMinor2860)) (Holds.concat (Holds.concat sectionMinor2862 sectionMinor2864) (Holds.concat sectionMinor2866 sectionMinor2868))) (Holds.concat (Holds.concat (Holds.concat sectionMinor2870 sectionMinor2872) (Holds.concat sectionMinor2874 sectionMinor2876)) (Holds.concat (Holds.concat sectionMinor2878 sectionMinor2880) (Holds.concat sectionMinor2882 sectionMinor2884))))

end Sic4.Anchor.Replay.Roots

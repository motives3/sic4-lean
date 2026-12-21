import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor2886 : Holds checkMinor 2886 2888 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2888 : Holds checkMinor 2888 2890 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2890 : Holds checkMinor 2890 2892 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2892 : Holds checkMinor 2892 2894 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2894 : Holds checkMinor 2894 2896 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2896 : Holds checkMinor 2896 2898 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2898 : Holds checkMinor 2898 2900 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2900 : Holds checkMinor 2900 2902 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2902 : Holds checkMinor 2902 2904 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2904 : Holds checkMinor 2904 2906 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2906 : Holds checkMinor 2906 2908 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2908 : Holds checkMinor 2908 2910 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2910 : Holds checkMinor 2910 2912 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2912 : Holds checkMinor 2912 2914 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2914 : Holds checkMinor 2914 2916 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2916 : Holds checkMinor 2916 2918 :=
  Span.holds (by decide +kernel)

theorem rangeMinor2886 : Holds checkMinor 2886 2918 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor2886 sectionMinor2888) (Holds.concat sectionMinor2890 sectionMinor2892)) (Holds.concat (Holds.concat sectionMinor2894 sectionMinor2896) (Holds.concat sectionMinor2898 sectionMinor2900))) (Holds.concat (Holds.concat (Holds.concat sectionMinor2902 sectionMinor2904) (Holds.concat sectionMinor2906 sectionMinor2908)) (Holds.concat (Holds.concat sectionMinor2910 sectionMinor2912) (Holds.concat sectionMinor2914 sectionMinor2916))))

end Sic4.Anchor.Replay.Roots

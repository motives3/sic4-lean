import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor2918 : Holds checkMinor 2918 2920 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2920 : Holds checkMinor 2920 2922 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2922 : Holds checkMinor 2922 2924 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2924 : Holds checkMinor 2924 2926 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2926 : Holds checkMinor 2926 2928 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2928 : Holds checkMinor 2928 2930 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2930 : Holds checkMinor 2930 2932 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2932 : Holds checkMinor 2932 2934 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2934 : Holds checkMinor 2934 2936 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2936 : Holds checkMinor 2936 2938 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2938 : Holds checkMinor 2938 2940 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2940 : Holds checkMinor 2940 2942 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2942 : Holds checkMinor 2942 2944 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2944 : Holds checkMinor 2944 2946 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2946 : Holds checkMinor 2946 2948 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2948 : Holds checkMinor 2948 2950 :=
  Span.holds (by decide +kernel)

theorem rangeMinor2918 : Holds checkMinor 2918 2950 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor2918 sectionMinor2920) (Holds.concat sectionMinor2922 sectionMinor2924)) (Holds.concat (Holds.concat sectionMinor2926 sectionMinor2928) (Holds.concat sectionMinor2930 sectionMinor2932))) (Holds.concat (Holds.concat (Holds.concat sectionMinor2934 sectionMinor2936) (Holds.concat sectionMinor2938 sectionMinor2940)) (Holds.concat (Holds.concat sectionMinor2942 sectionMinor2944) (Holds.concat sectionMinor2946 sectionMinor2948))))

end Sic4.Anchor.Replay.Roots

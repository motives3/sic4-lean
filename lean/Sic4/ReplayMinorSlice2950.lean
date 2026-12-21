import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor2950 : Holds checkMinor 2950 2952 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2952 : Holds checkMinor 2952 2954 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2954 : Holds checkMinor 2954 2956 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2956 : Holds checkMinor 2956 2958 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2958 : Holds checkMinor 2958 2960 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2960 : Holds checkMinor 2960 2962 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2962 : Holds checkMinor 2962 2964 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2964 : Holds checkMinor 2964 2966 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2966 : Holds checkMinor 2966 2968 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2968 : Holds checkMinor 2968 2970 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2970 : Holds checkMinor 2970 2972 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2972 : Holds checkMinor 2972 2974 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2974 : Holds checkMinor 2974 2976 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2976 : Holds checkMinor 2976 2978 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2978 : Holds checkMinor 2978 2980 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2980 : Holds checkMinor 2980 2982 :=
  Span.holds (by decide +kernel)

theorem rangeMinor2950 : Holds checkMinor 2950 2982 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor2950 sectionMinor2952) (Holds.concat sectionMinor2954 sectionMinor2956)) (Holds.concat (Holds.concat sectionMinor2958 sectionMinor2960) (Holds.concat sectionMinor2962 sectionMinor2964))) (Holds.concat (Holds.concat (Holds.concat sectionMinor2966 sectionMinor2968) (Holds.concat sectionMinor2970 sectionMinor2972)) (Holds.concat (Holds.concat sectionMinor2974 sectionMinor2976) (Holds.concat sectionMinor2978 sectionMinor2980))))

end Sic4.Anchor.Replay.Roots

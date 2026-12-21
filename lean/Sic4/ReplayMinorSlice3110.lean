import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor3110 : Holds checkMinor 3110 3112 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3112 : Holds checkMinor 3112 3114 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3114 : Holds checkMinor 3114 3116 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3116 : Holds checkMinor 3116 3118 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3118 : Holds checkMinor 3118 3120 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3120 : Holds checkMinor 3120 3122 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3122 : Holds checkMinor 3122 3124 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3124 : Holds checkMinor 3124 3126 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3126 : Holds checkMinor 3126 3128 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3128 : Holds checkMinor 3128 3130 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3130 : Holds checkMinor 3130 3132 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3132 : Holds checkMinor 3132 3134 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3134 : Holds checkMinor 3134 3136 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3136 : Holds checkMinor 3136 3138 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3138 : Holds checkMinor 3138 3140 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3140 : Holds checkMinor 3140 3142 :=
  Span.holds (by decide +kernel)

theorem rangeMinor3110 : Holds checkMinor 3110 3142 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor3110 sectionMinor3112) (Holds.concat sectionMinor3114 sectionMinor3116)) (Holds.concat (Holds.concat sectionMinor3118 sectionMinor3120) (Holds.concat sectionMinor3122 sectionMinor3124))) (Holds.concat (Holds.concat (Holds.concat sectionMinor3126 sectionMinor3128) (Holds.concat sectionMinor3130 sectionMinor3132)) (Holds.concat (Holds.concat sectionMinor3134 sectionMinor3136) (Holds.concat sectionMinor3138 sectionMinor3140))))

end Sic4.Anchor.Replay.Roots

import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor3078 : Holds checkMinor 3078 3080 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3080 : Holds checkMinor 3080 3082 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3082 : Holds checkMinor 3082 3084 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3084 : Holds checkMinor 3084 3086 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3086 : Holds checkMinor 3086 3088 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3088 : Holds checkMinor 3088 3090 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3090 : Holds checkMinor 3090 3092 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3092 : Holds checkMinor 3092 3094 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3094 : Holds checkMinor 3094 3096 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3096 : Holds checkMinor 3096 3098 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3098 : Holds checkMinor 3098 3100 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3100 : Holds checkMinor 3100 3102 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3102 : Holds checkMinor 3102 3104 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3104 : Holds checkMinor 3104 3106 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3106 : Holds checkMinor 3106 3108 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3108 : Holds checkMinor 3108 3110 :=
  Span.holds (by decide +kernel)

theorem rangeMinor3078 : Holds checkMinor 3078 3110 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor3078 sectionMinor3080) (Holds.concat sectionMinor3082 sectionMinor3084)) (Holds.concat (Holds.concat sectionMinor3086 sectionMinor3088) (Holds.concat sectionMinor3090 sectionMinor3092))) (Holds.concat (Holds.concat (Holds.concat sectionMinor3094 sectionMinor3096) (Holds.concat sectionMinor3098 sectionMinor3100)) (Holds.concat (Holds.concat sectionMinor3102 sectionMinor3104) (Holds.concat sectionMinor3106 sectionMinor3108))))

end Sic4.Anchor.Replay.Roots

import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor3046 : Holds checkMinor 3046 3048 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3048 : Holds checkMinor 3048 3050 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3050 : Holds checkMinor 3050 3052 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3052 : Holds checkMinor 3052 3054 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3054 : Holds checkMinor 3054 3056 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3056 : Holds checkMinor 3056 3058 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3058 : Holds checkMinor 3058 3060 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3060 : Holds checkMinor 3060 3062 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3062 : Holds checkMinor 3062 3064 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3064 : Holds checkMinor 3064 3066 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3066 : Holds checkMinor 3066 3068 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3068 : Holds checkMinor 3068 3070 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3070 : Holds checkMinor 3070 3072 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3072 : Holds checkMinor 3072 3074 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3074 : Holds checkMinor 3074 3076 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3076 : Holds checkMinor 3076 3078 :=
  Span.holds (by decide +kernel)

theorem rangeMinor3046 : Holds checkMinor 3046 3078 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor3046 sectionMinor3048) (Holds.concat sectionMinor3050 sectionMinor3052)) (Holds.concat (Holds.concat sectionMinor3054 sectionMinor3056) (Holds.concat sectionMinor3058 sectionMinor3060))) (Holds.concat (Holds.concat (Holds.concat sectionMinor3062 sectionMinor3064) (Holds.concat sectionMinor3066 sectionMinor3068)) (Holds.concat (Holds.concat sectionMinor3070 sectionMinor3072) (Holds.concat sectionMinor3074 sectionMinor3076))))

end Sic4.Anchor.Replay.Roots

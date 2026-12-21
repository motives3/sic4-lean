import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor3174 : Holds checkMinor 3174 3176 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3176 : Holds checkMinor 3176 3178 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3178 : Holds checkMinor 3178 3180 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3180 : Holds checkMinor 3180 3182 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3182 : Holds checkMinor 3182 3184 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3184 : Holds checkMinor 3184 3186 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3186 : Holds checkMinor 3186 3188 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3188 : Holds checkMinor 3188 3190 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3190 : Holds checkMinor 3190 3192 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3192 : Holds checkMinor 3192 3194 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3194 : Holds checkMinor 3194 3196 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3196 : Holds checkMinor 3196 3198 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3198 : Holds checkMinor 3198 3200 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3200 : Holds checkMinor 3200 3202 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3202 : Holds checkMinor 3202 3204 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3204 : Holds checkMinor 3204 3206 :=
  Span.holds (by decide +kernel)

theorem rangeMinor3174 : Holds checkMinor 3174 3206 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor3174 sectionMinor3176) (Holds.concat sectionMinor3178 sectionMinor3180)) (Holds.concat (Holds.concat sectionMinor3182 sectionMinor3184) (Holds.concat sectionMinor3186 sectionMinor3188))) (Holds.concat (Holds.concat (Holds.concat sectionMinor3190 sectionMinor3192) (Holds.concat sectionMinor3194 sectionMinor3196)) (Holds.concat (Holds.concat sectionMinor3198 sectionMinor3200) (Holds.concat sectionMinor3202 sectionMinor3204))))

end Sic4.Anchor.Replay.Roots

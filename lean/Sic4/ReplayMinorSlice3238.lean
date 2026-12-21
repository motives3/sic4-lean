import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor3238 : Holds checkMinor 3238 3240 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3240 : Holds checkMinor 3240 3242 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3242 : Holds checkMinor 3242 3244 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3244 : Holds checkMinor 3244 3246 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3246 : Holds checkMinor 3246 3248 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3248 : Holds checkMinor 3248 3250 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3250 : Holds checkMinor 3250 3252 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3252 : Holds checkMinor 3252 3254 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3254 : Holds checkMinor 3254 3256 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3256 : Holds checkMinor 3256 3258 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3258 : Holds checkMinor 3258 3260 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3260 : Holds checkMinor 3260 3262 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3262 : Holds checkMinor 3262 3264 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3264 : Holds checkMinor 3264 3266 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3266 : Holds checkMinor 3266 3268 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3268 : Holds checkMinor 3268 3270 :=
  Span.holds (by decide +kernel)

theorem rangeMinor3238 : Holds checkMinor 3238 3270 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor3238 sectionMinor3240) (Holds.concat sectionMinor3242 sectionMinor3244)) (Holds.concat (Holds.concat sectionMinor3246 sectionMinor3248) (Holds.concat sectionMinor3250 sectionMinor3252))) (Holds.concat (Holds.concat (Holds.concat sectionMinor3254 sectionMinor3256) (Holds.concat sectionMinor3258 sectionMinor3260)) (Holds.concat (Holds.concat sectionMinor3262 sectionMinor3264) (Holds.concat sectionMinor3266 sectionMinor3268))))

end Sic4.Anchor.Replay.Roots

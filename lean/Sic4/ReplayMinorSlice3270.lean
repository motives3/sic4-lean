import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor3270 : Holds checkMinor 3270 3272 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3272 : Holds checkMinor 3272 3274 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3274 : Holds checkMinor 3274 3276 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3276 : Holds checkMinor 3276 3278 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3278 : Holds checkMinor 3278 3280 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3280 : Holds checkMinor 3280 3282 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3282 : Holds checkMinor 3282 3284 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3284 : Holds checkMinor 3284 3286 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3286 : Holds checkMinor 3286 3288 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3288 : Holds checkMinor 3288 3290 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3290 : Holds checkMinor 3290 3292 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3292 : Holds checkMinor 3292 3294 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3294 : Holds checkMinor 3294 3296 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3296 : Holds checkMinor 3296 3298 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3298 : Holds checkMinor 3298 3300 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3300 : Holds checkMinor 3300 3302 :=
  Span.holds (by decide +kernel)

theorem rangeMinor3270 : Holds checkMinor 3270 3302 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor3270 sectionMinor3272) (Holds.concat sectionMinor3274 sectionMinor3276)) (Holds.concat (Holds.concat sectionMinor3278 sectionMinor3280) (Holds.concat sectionMinor3282 sectionMinor3284))) (Holds.concat (Holds.concat (Holds.concat sectionMinor3286 sectionMinor3288) (Holds.concat sectionMinor3290 sectionMinor3292)) (Holds.concat (Holds.concat sectionMinor3294 sectionMinor3296) (Holds.concat sectionMinor3298 sectionMinor3300))))

end Sic4.Anchor.Replay.Roots

import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor3334 : Holds checkMinor 3334 3336 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3336 : Holds checkMinor 3336 3338 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3338 : Holds checkMinor 3338 3340 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3340 : Holds checkMinor 3340 3342 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3342 : Holds checkMinor 3342 3344 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3344 : Holds checkMinor 3344 3346 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3346 : Holds checkMinor 3346 3348 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3348 : Holds checkMinor 3348 3350 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3350 : Holds checkMinor 3350 3352 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3352 : Holds checkMinor 3352 3354 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3354 : Holds checkMinor 3354 3356 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3356 : Holds checkMinor 3356 3358 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3358 : Holds checkMinor 3358 3360 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3360 : Holds checkMinor 3360 3362 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3362 : Holds checkMinor 3362 3364 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3364 : Holds checkMinor 3364 3366 :=
  Span.holds (by decide +kernel)

theorem rangeMinor3334 : Holds checkMinor 3334 3366 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor3334 sectionMinor3336) (Holds.concat sectionMinor3338 sectionMinor3340)) (Holds.concat (Holds.concat sectionMinor3342 sectionMinor3344) (Holds.concat sectionMinor3346 sectionMinor3348))) (Holds.concat (Holds.concat (Holds.concat sectionMinor3350 sectionMinor3352) (Holds.concat sectionMinor3354 sectionMinor3356)) (Holds.concat (Holds.concat sectionMinor3358 sectionMinor3360) (Holds.concat sectionMinor3362 sectionMinor3364))))

end Sic4.Anchor.Replay.Roots

import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor3366 : Holds checkMinor 3366 3368 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3368 : Holds checkMinor 3368 3370 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3370 : Holds checkMinor 3370 3372 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3372 : Holds checkMinor 3372 3374 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3374 : Holds checkMinor 3374 3376 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3376 : Holds checkMinor 3376 3378 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3378 : Holds checkMinor 3378 3380 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3380 : Holds checkMinor 3380 3382 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3382 : Holds checkMinor 3382 3384 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3384 : Holds checkMinor 3384 3386 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3386 : Holds checkMinor 3386 3388 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3388 : Holds checkMinor 3388 3390 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3390 : Holds checkMinor 3390 3392 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3392 : Holds checkMinor 3392 3394 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3394 : Holds checkMinor 3394 3396 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3396 : Holds checkMinor 3396 3398 :=
  Span.holds (by decide +kernel)

theorem rangeMinor3366 : Holds checkMinor 3366 3398 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor3366 sectionMinor3368) (Holds.concat sectionMinor3370 sectionMinor3372)) (Holds.concat (Holds.concat sectionMinor3374 sectionMinor3376) (Holds.concat sectionMinor3378 sectionMinor3380))) (Holds.concat (Holds.concat (Holds.concat sectionMinor3382 sectionMinor3384) (Holds.concat sectionMinor3386 sectionMinor3388)) (Holds.concat (Holds.concat sectionMinor3390 sectionMinor3392) (Holds.concat sectionMinor3394 sectionMinor3396))))

end Sic4.Anchor.Replay.Roots

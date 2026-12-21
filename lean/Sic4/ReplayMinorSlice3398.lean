import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor3398 : Holds checkMinor 3398 3400 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3400 : Holds checkMinor 3400 3402 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3402 : Holds checkMinor 3402 3404 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3404 : Holds checkMinor 3404 3406 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3406 : Holds checkMinor 3406 3408 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3408 : Holds checkMinor 3408 3410 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3410 : Holds checkMinor 3410 3412 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3412 : Holds checkMinor 3412 3414 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3414 : Holds checkMinor 3414 3416 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3416 : Holds checkMinor 3416 3418 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3418 : Holds checkMinor 3418 3420 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3420 : Holds checkMinor 3420 3422 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3422 : Holds checkMinor 3422 3424 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3424 : Holds checkMinor 3424 3426 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3426 : Holds checkMinor 3426 3428 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3428 : Holds checkMinor 3428 3430 :=
  Span.holds (by decide +kernel)

theorem rangeMinor3398 : Holds checkMinor 3398 3430 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor3398 sectionMinor3400) (Holds.concat sectionMinor3402 sectionMinor3404)) (Holds.concat (Holds.concat sectionMinor3406 sectionMinor3408) (Holds.concat sectionMinor3410 sectionMinor3412))) (Holds.concat (Holds.concat (Holds.concat sectionMinor3414 sectionMinor3416) (Holds.concat sectionMinor3418 sectionMinor3420)) (Holds.concat (Holds.concat sectionMinor3422 sectionMinor3424) (Holds.concat sectionMinor3426 sectionMinor3428))))

end Sic4.Anchor.Replay.Roots

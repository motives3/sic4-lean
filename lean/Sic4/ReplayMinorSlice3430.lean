import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor3430 : Holds checkMinor 3430 3432 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3432 : Holds checkMinor 3432 3434 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3434 : Holds checkMinor 3434 3436 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3436 : Holds checkMinor 3436 3438 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3438 : Holds checkMinor 3438 3440 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3440 : Holds checkMinor 3440 3442 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3442 : Holds checkMinor 3442 3444 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3444 : Holds checkMinor 3444 3446 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3446 : Holds checkMinor 3446 3448 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3448 : Holds checkMinor 3448 3450 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3450 : Holds checkMinor 3450 3452 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3452 : Holds checkMinor 3452 3454 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3454 : Holds checkMinor 3454 3456 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3456 : Holds checkMinor 3456 3458 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3458 : Holds checkMinor 3458 3460 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3460 : Holds checkMinor 3460 3462 :=
  Span.holds (by decide +kernel)

theorem rangeMinor3430 : Holds checkMinor 3430 3462 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor3430 sectionMinor3432) (Holds.concat sectionMinor3434 sectionMinor3436)) (Holds.concat (Holds.concat sectionMinor3438 sectionMinor3440) (Holds.concat sectionMinor3442 sectionMinor3444))) (Holds.concat (Holds.concat (Holds.concat sectionMinor3446 sectionMinor3448) (Holds.concat sectionMinor3450 sectionMinor3452)) (Holds.concat (Holds.concat sectionMinor3454 sectionMinor3456) (Holds.concat sectionMinor3458 sectionMinor3460))))

end Sic4.Anchor.Replay.Roots

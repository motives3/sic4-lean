import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor5446 : Holds checkMinor 5446 5448 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5448 : Holds checkMinor 5448 5450 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5450 : Holds checkMinor 5450 5452 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5452 : Holds checkMinor 5452 5454 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5454 : Holds checkMinor 5454 5456 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5456 : Holds checkMinor 5456 5458 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5458 : Holds checkMinor 5458 5460 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5460 : Holds checkMinor 5460 5462 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5462 : Holds checkMinor 5462 5464 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5464 : Holds checkMinor 5464 5466 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5466 : Holds checkMinor 5466 5468 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5468 : Holds checkMinor 5468 5470 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5470 : Holds checkMinor 5470 5472 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5472 : Holds checkMinor 5472 5474 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5474 : Holds checkMinor 5474 5476 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5476 : Holds checkMinor 5476 5478 :=
  Span.holds (by decide +kernel)

theorem rangeMinor5446 : Holds checkMinor 5446 5478 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor5446 sectionMinor5448) (Holds.concat sectionMinor5450 sectionMinor5452)) (Holds.concat (Holds.concat sectionMinor5454 sectionMinor5456) (Holds.concat sectionMinor5458 sectionMinor5460))) (Holds.concat (Holds.concat (Holds.concat sectionMinor5462 sectionMinor5464) (Holds.concat sectionMinor5466 sectionMinor5468)) (Holds.concat (Holds.concat sectionMinor5470 sectionMinor5472) (Holds.concat sectionMinor5474 sectionMinor5476))))

end Sic4.Anchor.Replay.Roots

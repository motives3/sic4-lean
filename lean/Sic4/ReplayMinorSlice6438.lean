import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor6438 : Holds checkMinor 6438 6440 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6440 : Holds checkMinor 6440 6442 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6442 : Holds checkMinor 6442 6444 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6444 : Holds checkMinor 6444 6446 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6446 : Holds checkMinor 6446 6448 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6448 : Holds checkMinor 6448 6450 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6450 : Holds checkMinor 6450 6452 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6452 : Holds checkMinor 6452 6454 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6454 : Holds checkMinor 6454 6456 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6456 : Holds checkMinor 6456 6458 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6458 : Holds checkMinor 6458 6460 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6460 : Holds checkMinor 6460 6462 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6462 : Holds checkMinor 6462 6464 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6464 : Holds checkMinor 6464 6466 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6466 : Holds checkMinor 6466 6468 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6468 : Holds checkMinor 6468 6470 :=
  Span.holds (by decide +kernel)

theorem rangeMinor6438 : Holds checkMinor 6438 6470 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor6438 sectionMinor6440) (Holds.concat sectionMinor6442 sectionMinor6444)) (Holds.concat (Holds.concat sectionMinor6446 sectionMinor6448) (Holds.concat sectionMinor6450 sectionMinor6452))) (Holds.concat (Holds.concat (Holds.concat sectionMinor6454 sectionMinor6456) (Holds.concat sectionMinor6458 sectionMinor6460)) (Holds.concat (Holds.concat sectionMinor6462 sectionMinor6464) (Holds.concat sectionMinor6466 sectionMinor6468))))

end Sic4.Anchor.Replay.Roots

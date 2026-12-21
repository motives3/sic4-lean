import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor7430 : Holds checkMinor 7430 7432 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7432 : Holds checkMinor 7432 7434 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7434 : Holds checkMinor 7434 7436 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7436 : Holds checkMinor 7436 7438 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7438 : Holds checkMinor 7438 7440 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7440 : Holds checkMinor 7440 7442 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7442 : Holds checkMinor 7442 7444 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7444 : Holds checkMinor 7444 7446 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7446 : Holds checkMinor 7446 7448 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7448 : Holds checkMinor 7448 7450 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7450 : Holds checkMinor 7450 7452 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7452 : Holds checkMinor 7452 7454 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7454 : Holds checkMinor 7454 7456 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7456 : Holds checkMinor 7456 7458 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7458 : Holds checkMinor 7458 7460 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7460 : Holds checkMinor 7460 7462 :=
  Span.holds (by decide +kernel)

theorem rangeMinor7430 : Holds checkMinor 7430 7462 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor7430 sectionMinor7432) (Holds.concat sectionMinor7434 sectionMinor7436)) (Holds.concat (Holds.concat sectionMinor7438 sectionMinor7440) (Holds.concat sectionMinor7442 sectionMinor7444))) (Holds.concat (Holds.concat (Holds.concat sectionMinor7446 sectionMinor7448) (Holds.concat sectionMinor7450 sectionMinor7452)) (Holds.concat (Holds.concat sectionMinor7454 sectionMinor7456) (Holds.concat sectionMinor7458 sectionMinor7460))))

end Sic4.Anchor.Replay.Roots

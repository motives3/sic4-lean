import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor422 : Holds checkMinor 422 424 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor424 : Holds checkMinor 424 426 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor426 : Holds checkMinor 426 428 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor428 : Holds checkMinor 428 430 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor430 : Holds checkMinor 430 432 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor432 : Holds checkMinor 432 434 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor434 : Holds checkMinor 434 436 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor436 : Holds checkMinor 436 438 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor438 : Holds checkMinor 438 440 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor440 : Holds checkMinor 440 442 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor442 : Holds checkMinor 442 444 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor444 : Holds checkMinor 444 446 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor446 : Holds checkMinor 446 448 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor448 : Holds checkMinor 448 450 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor450 : Holds checkMinor 450 452 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor452 : Holds checkMinor 452 454 :=
  Span.holds (by decide +kernel)

theorem rangeMinor422 : Holds checkMinor 422 454 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor422 sectionMinor424) (Holds.concat sectionMinor426 sectionMinor428)) (Holds.concat (Holds.concat sectionMinor430 sectionMinor432) (Holds.concat sectionMinor434 sectionMinor436))) (Holds.concat (Holds.concat (Holds.concat sectionMinor438 sectionMinor440) (Holds.concat sectionMinor442 sectionMinor444)) (Holds.concat (Holds.concat sectionMinor446 sectionMinor448) (Holds.concat sectionMinor450 sectionMinor452))))

end Sic4.Anchor.Replay.Roots

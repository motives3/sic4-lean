import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor5478 : Holds checkMinor 5478 5480 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5480 : Holds checkMinor 5480 5482 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5482 : Holds checkMinor 5482 5484 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5484 : Holds checkMinor 5484 5486 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5486 : Holds checkMinor 5486 5488 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5488 : Holds checkMinor 5488 5490 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5490 : Holds checkMinor 5490 5492 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5492 : Holds checkMinor 5492 5494 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5494 : Holds checkMinor 5494 5496 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5496 : Holds checkMinor 5496 5498 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5498 : Holds checkMinor 5498 5500 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5500 : Holds checkMinor 5500 5502 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5502 : Holds checkMinor 5502 5504 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5504 : Holds checkMinor 5504 5506 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5506 : Holds checkMinor 5506 5508 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5508 : Holds checkMinor 5508 5510 :=
  Span.holds (by decide +kernel)

theorem rangeMinor5478 : Holds checkMinor 5478 5510 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor5478 sectionMinor5480) (Holds.concat sectionMinor5482 sectionMinor5484)) (Holds.concat (Holds.concat sectionMinor5486 sectionMinor5488) (Holds.concat sectionMinor5490 sectionMinor5492))) (Holds.concat (Holds.concat (Holds.concat sectionMinor5494 sectionMinor5496) (Holds.concat sectionMinor5498 sectionMinor5500)) (Holds.concat (Holds.concat sectionMinor5502 sectionMinor5504) (Holds.concat sectionMinor5506 sectionMinor5508))))

end Sic4.Anchor.Replay.Roots

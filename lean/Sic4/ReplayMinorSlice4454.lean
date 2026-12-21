import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor4454 : Holds checkMinor 4454 4456 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4456 : Holds checkMinor 4456 4458 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4458 : Holds checkMinor 4458 4460 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4460 : Holds checkMinor 4460 4462 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4462 : Holds checkMinor 4462 4464 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4464 : Holds checkMinor 4464 4466 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4466 : Holds checkMinor 4466 4468 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4468 : Holds checkMinor 4468 4470 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4470 : Holds checkMinor 4470 4472 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4472 : Holds checkMinor 4472 4474 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4474 : Holds checkMinor 4474 4476 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4476 : Holds checkMinor 4476 4478 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4478 : Holds checkMinor 4478 4480 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4480 : Holds checkMinor 4480 4482 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4482 : Holds checkMinor 4482 4484 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4484 : Holds checkMinor 4484 4486 :=
  Span.holds (by decide +kernel)

theorem rangeMinor4454 : Holds checkMinor 4454 4486 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor4454 sectionMinor4456) (Holds.concat sectionMinor4458 sectionMinor4460)) (Holds.concat (Holds.concat sectionMinor4462 sectionMinor4464) (Holds.concat sectionMinor4466 sectionMinor4468))) (Holds.concat (Holds.concat (Holds.concat sectionMinor4470 sectionMinor4472) (Holds.concat sectionMinor4474 sectionMinor4476)) (Holds.concat (Holds.concat sectionMinor4478 sectionMinor4480) (Holds.concat sectionMinor4482 sectionMinor4484))))

end Sic4.Anchor.Replay.Roots

import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionQuery4448 : Holds checkQuery 4448 4464 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery4464 : Holds checkQuery 4464 4480 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery4480 : Holds checkQuery 4480 4496 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery4496 : Holds checkQuery 4496 4512 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery4512 : Holds checkQuery 4512 4528 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery4528 : Holds checkQuery 4528 4544 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery4544 : Holds checkQuery 4544 4560 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery4560 : Holds checkQuery 4560 4576 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery4576 : Holds checkQuery 4576 4592 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery4592 : Holds checkQuery 4592 4608 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery4608 : Holds checkQuery 4608 4624 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery4624 : Holds checkQuery 4624 4640 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery4640 : Holds checkQuery 4640 4656 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery4656 : Holds checkQuery 4656 4672 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery4672 : Holds checkQuery 4672 4688 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery4688 : Holds checkQuery 4688 4704 :=
  Span.holds (by decide +kernel)

theorem rangeQuery4448 : Holds checkQuery 4448 4704 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionQuery4448 sectionQuery4464) (Holds.concat sectionQuery4480 sectionQuery4496)) (Holds.concat (Holds.concat sectionQuery4512 sectionQuery4528) (Holds.concat sectionQuery4544 sectionQuery4560))) (Holds.concat (Holds.concat (Holds.concat sectionQuery4576 sectionQuery4592) (Holds.concat sectionQuery4608 sectionQuery4624)) (Holds.concat (Holds.concat sectionQuery4640 sectionQuery4656) (Holds.concat sectionQuery4672 sectionQuery4688))))

end Sic4.Anchor.Replay.Roots

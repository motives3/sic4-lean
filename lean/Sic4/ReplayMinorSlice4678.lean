import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor4678 : Holds checkMinor 4678 4680 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4680 : Holds checkMinor 4680 4682 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4682 : Holds checkMinor 4682 4684 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4684 : Holds checkMinor 4684 4686 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4686 : Holds checkMinor 4686 4688 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4688 : Holds checkMinor 4688 4690 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4690 : Holds checkMinor 4690 4692 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4692 : Holds checkMinor 4692 4694 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4694 : Holds checkMinor 4694 4696 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4696 : Holds checkMinor 4696 4698 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4698 : Holds checkMinor 4698 4700 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4700 : Holds checkMinor 4700 4702 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4702 : Holds checkMinor 4702 4704 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4704 : Holds checkMinor 4704 4706 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4706 : Holds checkMinor 4706 4708 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4708 : Holds checkMinor 4708 4710 :=
  Span.holds (by decide +kernel)

theorem rangeMinor4678 : Holds checkMinor 4678 4710 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor4678 sectionMinor4680) (Holds.concat sectionMinor4682 sectionMinor4684)) (Holds.concat (Holds.concat sectionMinor4686 sectionMinor4688) (Holds.concat sectionMinor4690 sectionMinor4692))) (Holds.concat (Holds.concat (Holds.concat sectionMinor4694 sectionMinor4696) (Holds.concat sectionMinor4698 sectionMinor4700)) (Holds.concat (Holds.concat sectionMinor4702 sectionMinor4704) (Holds.concat sectionMinor4706 sectionMinor4708))))

end Sic4.Anchor.Replay.Roots

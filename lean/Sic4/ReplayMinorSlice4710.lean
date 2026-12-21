import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor4710 : Holds checkMinor 4710 4712 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4712 : Holds checkMinor 4712 4714 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4714 : Holds checkMinor 4714 4716 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4716 : Holds checkMinor 4716 4718 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4718 : Holds checkMinor 4718 4720 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4720 : Holds checkMinor 4720 4722 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4722 : Holds checkMinor 4722 4724 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4724 : Holds checkMinor 4724 4726 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4726 : Holds checkMinor 4726 4728 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4728 : Holds checkMinor 4728 4730 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4730 : Holds checkMinor 4730 4732 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4732 : Holds checkMinor 4732 4734 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4734 : Holds checkMinor 4734 4736 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4736 : Holds checkMinor 4736 4738 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4738 : Holds checkMinor 4738 4740 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4740 : Holds checkMinor 4740 4742 :=
  Span.holds (by decide +kernel)

theorem rangeMinor4710 : Holds checkMinor 4710 4742 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor4710 sectionMinor4712) (Holds.concat sectionMinor4714 sectionMinor4716)) (Holds.concat (Holds.concat sectionMinor4718 sectionMinor4720) (Holds.concat sectionMinor4722 sectionMinor4724))) (Holds.concat (Holds.concat (Holds.concat sectionMinor4726 sectionMinor4728) (Holds.concat sectionMinor4730 sectionMinor4732)) (Holds.concat (Holds.concat sectionMinor4734 sectionMinor4736) (Holds.concat sectionMinor4738 sectionMinor4740))))

end Sic4.Anchor.Replay.Roots

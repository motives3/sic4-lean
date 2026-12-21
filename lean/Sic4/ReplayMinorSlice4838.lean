import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor4838 : Holds checkMinor 4838 4840 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4840 : Holds checkMinor 4840 4842 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4842 : Holds checkMinor 4842 4844 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4844 : Holds checkMinor 4844 4846 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4846 : Holds checkMinor 4846 4848 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4848 : Holds checkMinor 4848 4850 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4850 : Holds checkMinor 4850 4852 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4852 : Holds checkMinor 4852 4854 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4854 : Holds checkMinor 4854 4856 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4856 : Holds checkMinor 4856 4858 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4858 : Holds checkMinor 4858 4860 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4860 : Holds checkMinor 4860 4862 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4862 : Holds checkMinor 4862 4864 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4864 : Holds checkMinor 4864 4866 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4866 : Holds checkMinor 4866 4868 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4868 : Holds checkMinor 4868 4870 :=
  Span.holds (by decide +kernel)

theorem rangeMinor4838 : Holds checkMinor 4838 4870 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor4838 sectionMinor4840) (Holds.concat sectionMinor4842 sectionMinor4844)) (Holds.concat (Holds.concat sectionMinor4846 sectionMinor4848) (Holds.concat sectionMinor4850 sectionMinor4852))) (Holds.concat (Holds.concat (Holds.concat sectionMinor4854 sectionMinor4856) (Holds.concat sectionMinor4858 sectionMinor4860)) (Holds.concat (Holds.concat sectionMinor4862 sectionMinor4864) (Holds.concat sectionMinor4866 sectionMinor4868))))

end Sic4.Anchor.Replay.Roots

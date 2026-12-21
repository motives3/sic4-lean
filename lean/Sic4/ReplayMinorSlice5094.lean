import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor5094 : Holds checkMinor 5094 5096 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5096 : Holds checkMinor 5096 5098 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5098 : Holds checkMinor 5098 5100 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5100 : Holds checkMinor 5100 5102 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5102 : Holds checkMinor 5102 5104 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5104 : Holds checkMinor 5104 5106 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5106 : Holds checkMinor 5106 5108 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5108 : Holds checkMinor 5108 5110 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5110 : Holds checkMinor 5110 5112 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5112 : Holds checkMinor 5112 5114 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5114 : Holds checkMinor 5114 5116 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5116 : Holds checkMinor 5116 5118 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5118 : Holds checkMinor 5118 5120 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5120 : Holds checkMinor 5120 5122 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5122 : Holds checkMinor 5122 5124 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5124 : Holds checkMinor 5124 5126 :=
  Span.holds (by decide +kernel)

theorem rangeMinor5094 : Holds checkMinor 5094 5126 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor5094 sectionMinor5096) (Holds.concat sectionMinor5098 sectionMinor5100)) (Holds.concat (Holds.concat sectionMinor5102 sectionMinor5104) (Holds.concat sectionMinor5106 sectionMinor5108))) (Holds.concat (Holds.concat (Holds.concat sectionMinor5110 sectionMinor5112) (Holds.concat sectionMinor5114 sectionMinor5116)) (Holds.concat (Holds.concat sectionMinor5118 sectionMinor5120) (Holds.concat sectionMinor5122 sectionMinor5124))))

end Sic4.Anchor.Replay.Roots

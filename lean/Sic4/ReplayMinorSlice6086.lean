import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor6086 : Holds checkMinor 6086 6088 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6088 : Holds checkMinor 6088 6090 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6090 : Holds checkMinor 6090 6092 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6092 : Holds checkMinor 6092 6094 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6094 : Holds checkMinor 6094 6096 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6096 : Holds checkMinor 6096 6098 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6098 : Holds checkMinor 6098 6100 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6100 : Holds checkMinor 6100 6102 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6102 : Holds checkMinor 6102 6104 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6104 : Holds checkMinor 6104 6106 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6106 : Holds checkMinor 6106 6108 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6108 : Holds checkMinor 6108 6110 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6110 : Holds checkMinor 6110 6112 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6112 : Holds checkMinor 6112 6114 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6114 : Holds checkMinor 6114 6116 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6116 : Holds checkMinor 6116 6118 :=
  Span.holds (by decide +kernel)

theorem rangeMinor6086 : Holds checkMinor 6086 6118 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor6086 sectionMinor6088) (Holds.concat sectionMinor6090 sectionMinor6092)) (Holds.concat (Holds.concat sectionMinor6094 sectionMinor6096) (Holds.concat sectionMinor6098 sectionMinor6100))) (Holds.concat (Holds.concat (Holds.concat sectionMinor6102 sectionMinor6104) (Holds.concat sectionMinor6106 sectionMinor6108)) (Holds.concat (Holds.concat sectionMinor6110 sectionMinor6112) (Holds.concat sectionMinor6114 sectionMinor6116))))

end Sic4.Anchor.Replay.Roots

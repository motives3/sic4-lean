import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor6054 : Holds checkMinor 6054 6056 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6056 : Holds checkMinor 6056 6058 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6058 : Holds checkMinor 6058 6060 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6060 : Holds checkMinor 6060 6062 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6062 : Holds checkMinor 6062 6064 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6064 : Holds checkMinor 6064 6066 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6066 : Holds checkMinor 6066 6068 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6068 : Holds checkMinor 6068 6070 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6070 : Holds checkMinor 6070 6072 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6072 : Holds checkMinor 6072 6074 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6074 : Holds checkMinor 6074 6076 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6076 : Holds checkMinor 6076 6078 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6078 : Holds checkMinor 6078 6080 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6080 : Holds checkMinor 6080 6082 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6082 : Holds checkMinor 6082 6084 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6084 : Holds checkMinor 6084 6086 :=
  Span.holds (by decide +kernel)

theorem rangeMinor6054 : Holds checkMinor 6054 6086 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor6054 sectionMinor6056) (Holds.concat sectionMinor6058 sectionMinor6060)) (Holds.concat (Holds.concat sectionMinor6062 sectionMinor6064) (Holds.concat sectionMinor6066 sectionMinor6068))) (Holds.concat (Holds.concat (Holds.concat sectionMinor6070 sectionMinor6072) (Holds.concat sectionMinor6074 sectionMinor6076)) (Holds.concat (Holds.concat sectionMinor6078 sectionMinor6080) (Holds.concat sectionMinor6082 sectionMinor6084))))

end Sic4.Anchor.Replay.Roots

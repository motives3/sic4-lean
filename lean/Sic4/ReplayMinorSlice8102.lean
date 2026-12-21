import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor8102 : Holds checkMinor 8102 8104 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor8104 : Holds checkMinor 8104 8106 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor8106 : Holds checkMinor 8106 8108 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor8108 : Holds checkMinor 8108 8110 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor8110 : Holds checkMinor 8110 8112 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor8112 : Holds checkMinor 8112 8114 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor8114 : Holds checkMinor 8114 8116 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor8116 : Holds checkMinor 8116 8118 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor8118 : Holds checkMinor 8118 8120 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor8120 : Holds checkMinor 8120 8122 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor8122 : Holds checkMinor 8122 8124 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor8124 : Holds checkMinor 8124 8126 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor8126 : Holds checkMinor 8126 8128 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor8128 : Holds checkMinor 8128 8130 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor8130 : Holds checkMinor 8130 8132 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor8132 : Holds checkMinor 8132 8134 :=
  Span.holds (by decide +kernel)

theorem rangeMinor8102 : Holds checkMinor 8102 8134 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor8102 sectionMinor8104) (Holds.concat sectionMinor8106 sectionMinor8108)) (Holds.concat (Holds.concat sectionMinor8110 sectionMinor8112) (Holds.concat sectionMinor8114 sectionMinor8116))) (Holds.concat (Holds.concat (Holds.concat sectionMinor8118 sectionMinor8120) (Holds.concat sectionMinor8122 sectionMinor8124)) (Holds.concat (Holds.concat sectionMinor8126 sectionMinor8128) (Holds.concat sectionMinor8130 sectionMinor8132))))

end Sic4.Anchor.Replay.Roots

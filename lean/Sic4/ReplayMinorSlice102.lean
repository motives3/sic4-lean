import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor102 : Holds checkMinor 102 104 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor104 : Holds checkMinor 104 106 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor106 : Holds checkMinor 106 108 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor108 : Holds checkMinor 108 110 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor110 : Holds checkMinor 110 112 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor112 : Holds checkMinor 112 114 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor114 : Holds checkMinor 114 116 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor116 : Holds checkMinor 116 118 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor118 : Holds checkMinor 118 120 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor120 : Holds checkMinor 120 122 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor122 : Holds checkMinor 122 124 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor124 : Holds checkMinor 124 126 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor126 : Holds checkMinor 126 128 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor128 : Holds checkMinor 128 130 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor130 : Holds checkMinor 130 132 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor132 : Holds checkMinor 132 134 :=
  Span.holds (by decide +kernel)

theorem rangeMinor102 : Holds checkMinor 102 134 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor102 sectionMinor104) (Holds.concat sectionMinor106 sectionMinor108)) (Holds.concat (Holds.concat sectionMinor110 sectionMinor112) (Holds.concat sectionMinor114 sectionMinor116))) (Holds.concat (Holds.concat (Holds.concat sectionMinor118 sectionMinor120) (Holds.concat sectionMinor122 sectionMinor124)) (Holds.concat (Holds.concat sectionMinor126 sectionMinor128) (Holds.concat sectionMinor130 sectionMinor132))))

end Sic4.Anchor.Replay.Roots

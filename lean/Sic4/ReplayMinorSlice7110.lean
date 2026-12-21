import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor7110 : Holds checkMinor 7110 7112 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7112 : Holds checkMinor 7112 7114 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7114 : Holds checkMinor 7114 7116 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7116 : Holds checkMinor 7116 7118 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7118 : Holds checkMinor 7118 7120 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7120 : Holds checkMinor 7120 7122 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7122 : Holds checkMinor 7122 7124 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7124 : Holds checkMinor 7124 7126 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7126 : Holds checkMinor 7126 7128 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7128 : Holds checkMinor 7128 7130 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7130 : Holds checkMinor 7130 7132 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7132 : Holds checkMinor 7132 7134 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7134 : Holds checkMinor 7134 7136 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7136 : Holds checkMinor 7136 7138 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7138 : Holds checkMinor 7138 7140 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7140 : Holds checkMinor 7140 7142 :=
  Span.holds (by decide +kernel)

theorem rangeMinor7110 : Holds checkMinor 7110 7142 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor7110 sectionMinor7112) (Holds.concat sectionMinor7114 sectionMinor7116)) (Holds.concat (Holds.concat sectionMinor7118 sectionMinor7120) (Holds.concat sectionMinor7122 sectionMinor7124))) (Holds.concat (Holds.concat (Holds.concat sectionMinor7126 sectionMinor7128) (Holds.concat sectionMinor7130 sectionMinor7132)) (Holds.concat (Holds.concat sectionMinor7134 sectionMinor7136) (Holds.concat sectionMinor7138 sectionMinor7140))))

end Sic4.Anchor.Replay.Roots

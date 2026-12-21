import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor134 : Holds checkMinor 134 136 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor136 : Holds checkMinor 136 138 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor138 : Holds checkMinor 138 140 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor140 : Holds checkMinor 140 142 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor142 : Holds checkMinor 142 144 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor144 : Holds checkMinor 144 146 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor146 : Holds checkMinor 146 148 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor148 : Holds checkMinor 148 150 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor150 : Holds checkMinor 150 152 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor152 : Holds checkMinor 152 154 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor154 : Holds checkMinor 154 156 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor156 : Holds checkMinor 156 158 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor158 : Holds checkMinor 158 160 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor160 : Holds checkMinor 160 162 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor162 : Holds checkMinor 162 164 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor164 : Holds checkMinor 164 166 :=
  Span.holds (by decide +kernel)

theorem rangeMinor134 : Holds checkMinor 134 166 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor134 sectionMinor136) (Holds.concat sectionMinor138 sectionMinor140)) (Holds.concat (Holds.concat sectionMinor142 sectionMinor144) (Holds.concat sectionMinor146 sectionMinor148))) (Holds.concat (Holds.concat (Holds.concat sectionMinor150 sectionMinor152) (Holds.concat sectionMinor154 sectionMinor156)) (Holds.concat (Holds.concat sectionMinor158 sectionMinor160) (Holds.concat sectionMinor162 sectionMinor164))))

end Sic4.Anchor.Replay.Roots

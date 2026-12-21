import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor8134 : Holds checkMinor 8134 8136 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor8136 : Holds checkMinor 8136 8138 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor8138 : Holds checkMinor 8138 8140 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor8140 : Holds checkMinor 8140 8142 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor8142 : Holds checkMinor 8142 8144 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor8144 : Holds checkMinor 8144 8146 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor8146 : Holds checkMinor 8146 8148 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor8148 : Holds checkMinor 8148 8150 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor8150 : Holds checkMinor 8150 8152 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor8152 : Holds checkMinor 8152 8154 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor8154 : Holds checkMinor 8154 8156 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor8156 : Holds checkMinor 8156 8158 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor8158 : Holds checkMinor 8158 8160 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor8160 : Holds checkMinor 8160 8162 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor8162 : Holds checkMinor 8162 8164 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor8164 : Holds checkMinor 8164 8166 :=
  Span.holds (by decide +kernel)

theorem rangeMinor8134 : Holds checkMinor 8134 8166 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor8134 sectionMinor8136) (Holds.concat sectionMinor8138 sectionMinor8140)) (Holds.concat (Holds.concat sectionMinor8142 sectionMinor8144) (Holds.concat sectionMinor8146 sectionMinor8148))) (Holds.concat (Holds.concat (Holds.concat sectionMinor8150 sectionMinor8152) (Holds.concat sectionMinor8154 sectionMinor8156)) (Holds.concat (Holds.concat sectionMinor8158 sectionMinor8160) (Holds.concat sectionMinor8162 sectionMinor8164))))

end Sic4.Anchor.Replay.Roots

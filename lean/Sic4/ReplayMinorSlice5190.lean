import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor5190 : Holds checkMinor 5190 5192 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5192 : Holds checkMinor 5192 5194 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5194 : Holds checkMinor 5194 5196 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5196 : Holds checkMinor 5196 5198 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5198 : Holds checkMinor 5198 5200 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5200 : Holds checkMinor 5200 5202 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5202 : Holds checkMinor 5202 5204 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5204 : Holds checkMinor 5204 5206 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5206 : Holds checkMinor 5206 5208 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5208 : Holds checkMinor 5208 5210 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5210 : Holds checkMinor 5210 5212 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5212 : Holds checkMinor 5212 5214 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5214 : Holds checkMinor 5214 5216 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5216 : Holds checkMinor 5216 5218 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5218 : Holds checkMinor 5218 5220 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5220 : Holds checkMinor 5220 5222 :=
  Span.holds (by decide +kernel)

theorem rangeMinor5190 : Holds checkMinor 5190 5222 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor5190 sectionMinor5192) (Holds.concat sectionMinor5194 sectionMinor5196)) (Holds.concat (Holds.concat sectionMinor5198 sectionMinor5200) (Holds.concat sectionMinor5202 sectionMinor5204))) (Holds.concat (Holds.concat (Holds.concat sectionMinor5206 sectionMinor5208) (Holds.concat sectionMinor5210 sectionMinor5212)) (Holds.concat (Holds.concat sectionMinor5214 sectionMinor5216) (Holds.concat sectionMinor5218 sectionMinor5220))))

end Sic4.Anchor.Replay.Roots

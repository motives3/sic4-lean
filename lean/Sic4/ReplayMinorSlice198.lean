import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor198 : Holds checkMinor 198 200 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor200 : Holds checkMinor 200 202 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor202 : Holds checkMinor 202 204 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor204 : Holds checkMinor 204 206 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor206 : Holds checkMinor 206 208 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor208 : Holds checkMinor 208 210 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor210 : Holds checkMinor 210 212 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor212 : Holds checkMinor 212 214 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor214 : Holds checkMinor 214 216 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor216 : Holds checkMinor 216 218 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor218 : Holds checkMinor 218 220 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor220 : Holds checkMinor 220 222 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor222 : Holds checkMinor 222 224 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor224 : Holds checkMinor 224 226 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor226 : Holds checkMinor 226 228 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor228 : Holds checkMinor 228 230 :=
  Span.holds (by decide +kernel)

theorem rangeMinor198 : Holds checkMinor 198 230 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor198 sectionMinor200) (Holds.concat sectionMinor202 sectionMinor204)) (Holds.concat (Holds.concat sectionMinor206 sectionMinor208) (Holds.concat sectionMinor210 sectionMinor212))) (Holds.concat (Holds.concat (Holds.concat sectionMinor214 sectionMinor216) (Holds.concat sectionMinor218 sectionMinor220)) (Holds.concat (Holds.concat sectionMinor222 sectionMinor224) (Holds.concat sectionMinor226 sectionMinor228))))

end Sic4.Anchor.Replay.Roots

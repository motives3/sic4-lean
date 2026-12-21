import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor5254 : Holds checkMinor 5254 5256 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5256 : Holds checkMinor 5256 5258 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5258 : Holds checkMinor 5258 5260 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5260 : Holds checkMinor 5260 5262 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5262 : Holds checkMinor 5262 5264 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5264 : Holds checkMinor 5264 5266 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5266 : Holds checkMinor 5266 5268 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5268 : Holds checkMinor 5268 5270 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5270 : Holds checkMinor 5270 5272 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5272 : Holds checkMinor 5272 5274 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5274 : Holds checkMinor 5274 5276 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5276 : Holds checkMinor 5276 5278 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5278 : Holds checkMinor 5278 5280 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5280 : Holds checkMinor 5280 5282 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5282 : Holds checkMinor 5282 5284 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5284 : Holds checkMinor 5284 5286 :=
  Span.holds (by decide +kernel)

theorem rangeMinor5254 : Holds checkMinor 5254 5286 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor5254 sectionMinor5256) (Holds.concat sectionMinor5258 sectionMinor5260)) (Holds.concat (Holds.concat sectionMinor5262 sectionMinor5264) (Holds.concat sectionMinor5266 sectionMinor5268))) (Holds.concat (Holds.concat (Holds.concat sectionMinor5270 sectionMinor5272) (Holds.concat sectionMinor5274 sectionMinor5276)) (Holds.concat (Holds.concat sectionMinor5278 sectionMinor5280) (Holds.concat sectionMinor5282 sectionMinor5284))))

end Sic4.Anchor.Replay.Roots

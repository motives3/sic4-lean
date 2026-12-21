import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor262 : Holds checkMinor 262 264 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor264 : Holds checkMinor 264 266 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor266 : Holds checkMinor 266 268 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor268 : Holds checkMinor 268 270 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor270 : Holds checkMinor 270 272 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor272 : Holds checkMinor 272 274 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor274 : Holds checkMinor 274 276 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor276 : Holds checkMinor 276 278 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor278 : Holds checkMinor 278 280 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor280 : Holds checkMinor 280 282 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor282 : Holds checkMinor 282 284 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor284 : Holds checkMinor 284 286 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor286 : Holds checkMinor 286 288 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor288 : Holds checkMinor 288 290 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor290 : Holds checkMinor 290 292 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor292 : Holds checkMinor 292 294 :=
  Span.holds (by decide +kernel)

theorem rangeMinor262 : Holds checkMinor 262 294 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor262 sectionMinor264) (Holds.concat sectionMinor266 sectionMinor268)) (Holds.concat (Holds.concat sectionMinor270 sectionMinor272) (Holds.concat sectionMinor274 sectionMinor276))) (Holds.concat (Holds.concat (Holds.concat sectionMinor278 sectionMinor280) (Holds.concat sectionMinor282 sectionMinor284)) (Holds.concat (Holds.concat sectionMinor286 sectionMinor288) (Holds.concat sectionMinor290 sectionMinor292))))

end Sic4.Anchor.Replay.Roots

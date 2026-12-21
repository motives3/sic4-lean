import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor6342 : Holds checkMinor 6342 6344 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6344 : Holds checkMinor 6344 6346 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6346 : Holds checkMinor 6346 6348 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6348 : Holds checkMinor 6348 6350 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6350 : Holds checkMinor 6350 6352 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6352 : Holds checkMinor 6352 6354 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6354 : Holds checkMinor 6354 6356 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6356 : Holds checkMinor 6356 6358 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6358 : Holds checkMinor 6358 6360 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6360 : Holds checkMinor 6360 6362 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6362 : Holds checkMinor 6362 6364 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6364 : Holds checkMinor 6364 6366 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6366 : Holds checkMinor 6366 6368 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6368 : Holds checkMinor 6368 6370 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6370 : Holds checkMinor 6370 6372 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6372 : Holds checkMinor 6372 6374 :=
  Span.holds (by decide +kernel)

theorem rangeMinor6342 : Holds checkMinor 6342 6374 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor6342 sectionMinor6344) (Holds.concat sectionMinor6346 sectionMinor6348)) (Holds.concat (Holds.concat sectionMinor6350 sectionMinor6352) (Holds.concat sectionMinor6354 sectionMinor6356))) (Holds.concat (Holds.concat (Holds.concat sectionMinor6358 sectionMinor6360) (Holds.concat sectionMinor6362 sectionMinor6364)) (Holds.concat (Holds.concat sectionMinor6366 sectionMinor6368) (Holds.concat sectionMinor6370 sectionMinor6372))))

end Sic4.Anchor.Replay.Roots

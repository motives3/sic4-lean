import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor6310 : Holds checkMinor 6310 6312 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6312 : Holds checkMinor 6312 6314 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6314 : Holds checkMinor 6314 6316 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6316 : Holds checkMinor 6316 6318 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6318 : Holds checkMinor 6318 6320 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6320 : Holds checkMinor 6320 6322 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6322 : Holds checkMinor 6322 6324 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6324 : Holds checkMinor 6324 6326 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6326 : Holds checkMinor 6326 6328 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6328 : Holds checkMinor 6328 6330 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6330 : Holds checkMinor 6330 6332 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6332 : Holds checkMinor 6332 6334 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6334 : Holds checkMinor 6334 6336 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6336 : Holds checkMinor 6336 6338 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6338 : Holds checkMinor 6338 6340 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6340 : Holds checkMinor 6340 6342 :=
  Span.holds (by decide +kernel)

theorem rangeMinor6310 : Holds checkMinor 6310 6342 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor6310 sectionMinor6312) (Holds.concat sectionMinor6314 sectionMinor6316)) (Holds.concat (Holds.concat sectionMinor6318 sectionMinor6320) (Holds.concat sectionMinor6322 sectionMinor6324))) (Holds.concat (Holds.concat (Holds.concat sectionMinor6326 sectionMinor6328) (Holds.concat sectionMinor6330 sectionMinor6332)) (Holds.concat (Holds.concat sectionMinor6334 sectionMinor6336) (Holds.concat sectionMinor6338 sectionMinor6340))))

end Sic4.Anchor.Replay.Roots

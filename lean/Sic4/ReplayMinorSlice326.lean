import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor326 : Holds checkMinor 326 328 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor328 : Holds checkMinor 328 330 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor330 : Holds checkMinor 330 332 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor332 : Holds checkMinor 332 334 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor334 : Holds checkMinor 334 336 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor336 : Holds checkMinor 336 338 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor338 : Holds checkMinor 338 340 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor340 : Holds checkMinor 340 342 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor342 : Holds checkMinor 342 344 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor344 : Holds checkMinor 344 346 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor346 : Holds checkMinor 346 348 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor348 : Holds checkMinor 348 350 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor350 : Holds checkMinor 350 352 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor352 : Holds checkMinor 352 354 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor354 : Holds checkMinor 354 356 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor356 : Holds checkMinor 356 358 :=
  Span.holds (by decide +kernel)

theorem rangeMinor326 : Holds checkMinor 326 358 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor326 sectionMinor328) (Holds.concat sectionMinor330 sectionMinor332)) (Holds.concat (Holds.concat sectionMinor334 sectionMinor336) (Holds.concat sectionMinor338 sectionMinor340))) (Holds.concat (Holds.concat (Holds.concat sectionMinor342 sectionMinor344) (Holds.concat sectionMinor346 sectionMinor348)) (Holds.concat (Holds.concat sectionMinor350 sectionMinor352) (Holds.concat sectionMinor354 sectionMinor356))))

end Sic4.Anchor.Replay.Roots

import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor4326 : Holds checkMinor 4326 4328 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4328 : Holds checkMinor 4328 4330 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4330 : Holds checkMinor 4330 4332 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4332 : Holds checkMinor 4332 4334 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4334 : Holds checkMinor 4334 4336 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4336 : Holds checkMinor 4336 4338 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4338 : Holds checkMinor 4338 4340 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4340 : Holds checkMinor 4340 4342 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4342 : Holds checkMinor 4342 4344 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4344 : Holds checkMinor 4344 4346 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4346 : Holds checkMinor 4346 4348 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4348 : Holds checkMinor 4348 4350 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4350 : Holds checkMinor 4350 4352 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4352 : Holds checkMinor 4352 4354 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4354 : Holds checkMinor 4354 4356 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4356 : Holds checkMinor 4356 4358 :=
  Span.holds (by decide +kernel)

theorem rangeMinor4326 : Holds checkMinor 4326 4358 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor4326 sectionMinor4328) (Holds.concat sectionMinor4330 sectionMinor4332)) (Holds.concat (Holds.concat sectionMinor4334 sectionMinor4336) (Holds.concat sectionMinor4338 sectionMinor4340))) (Holds.concat (Holds.concat (Holds.concat sectionMinor4342 sectionMinor4344) (Holds.concat sectionMinor4346 sectionMinor4348)) (Holds.concat (Holds.concat sectionMinor4350 sectionMinor4352) (Holds.concat sectionMinor4354 sectionMinor4356))))

end Sic4.Anchor.Replay.Roots

import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor4358 : Holds checkMinor 4358 4360 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4360 : Holds checkMinor 4360 4362 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4362 : Holds checkMinor 4362 4364 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4364 : Holds checkMinor 4364 4366 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4366 : Holds checkMinor 4366 4368 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4368 : Holds checkMinor 4368 4370 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4370 : Holds checkMinor 4370 4372 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4372 : Holds checkMinor 4372 4374 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4374 : Holds checkMinor 4374 4376 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4376 : Holds checkMinor 4376 4378 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4378 : Holds checkMinor 4378 4380 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4380 : Holds checkMinor 4380 4382 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4382 : Holds checkMinor 4382 4384 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4384 : Holds checkMinor 4384 4386 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4386 : Holds checkMinor 4386 4388 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4388 : Holds checkMinor 4388 4390 :=
  Span.holds (by decide +kernel)

theorem rangeMinor4358 : Holds checkMinor 4358 4390 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor4358 sectionMinor4360) (Holds.concat sectionMinor4362 sectionMinor4364)) (Holds.concat (Holds.concat sectionMinor4366 sectionMinor4368) (Holds.concat sectionMinor4370 sectionMinor4372))) (Holds.concat (Holds.concat (Holds.concat sectionMinor4374 sectionMinor4376) (Holds.concat sectionMinor4378 sectionMinor4380)) (Holds.concat (Holds.concat sectionMinor4382 sectionMinor4384) (Holds.concat sectionMinor4386 sectionMinor4388))))

end Sic4.Anchor.Replay.Roots

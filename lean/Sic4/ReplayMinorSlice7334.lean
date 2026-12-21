import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor7334 : Holds checkMinor 7334 7336 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7336 : Holds checkMinor 7336 7338 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7338 : Holds checkMinor 7338 7340 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7340 : Holds checkMinor 7340 7342 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7342 : Holds checkMinor 7342 7344 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7344 : Holds checkMinor 7344 7346 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7346 : Holds checkMinor 7346 7348 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7348 : Holds checkMinor 7348 7350 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7350 : Holds checkMinor 7350 7352 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7352 : Holds checkMinor 7352 7354 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7354 : Holds checkMinor 7354 7356 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7356 : Holds checkMinor 7356 7358 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7358 : Holds checkMinor 7358 7360 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7360 : Holds checkMinor 7360 7362 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7362 : Holds checkMinor 7362 7364 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7364 : Holds checkMinor 7364 7366 :=
  Span.holds (by decide +kernel)

theorem rangeMinor7334 : Holds checkMinor 7334 7366 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor7334 sectionMinor7336) (Holds.concat sectionMinor7338 sectionMinor7340)) (Holds.concat (Holds.concat sectionMinor7342 sectionMinor7344) (Holds.concat sectionMinor7346 sectionMinor7348))) (Holds.concat (Holds.concat (Holds.concat sectionMinor7350 sectionMinor7352) (Holds.concat sectionMinor7354 sectionMinor7356)) (Holds.concat (Holds.concat sectionMinor7358 sectionMinor7360) (Holds.concat sectionMinor7362 sectionMinor7364))))

end Sic4.Anchor.Replay.Roots

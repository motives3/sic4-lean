import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor7366 : Holds checkMinor 7366 7368 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7368 : Holds checkMinor 7368 7370 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7370 : Holds checkMinor 7370 7372 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7372 : Holds checkMinor 7372 7374 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7374 : Holds checkMinor 7374 7376 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7376 : Holds checkMinor 7376 7378 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7378 : Holds checkMinor 7378 7380 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7380 : Holds checkMinor 7380 7382 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7382 : Holds checkMinor 7382 7384 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7384 : Holds checkMinor 7384 7386 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7386 : Holds checkMinor 7386 7388 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7388 : Holds checkMinor 7388 7390 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7390 : Holds checkMinor 7390 7392 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7392 : Holds checkMinor 7392 7394 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7394 : Holds checkMinor 7394 7396 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7396 : Holds checkMinor 7396 7398 :=
  Span.holds (by decide +kernel)

theorem rangeMinor7366 : Holds checkMinor 7366 7398 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor7366 sectionMinor7368) (Holds.concat sectionMinor7370 sectionMinor7372)) (Holds.concat (Holds.concat sectionMinor7374 sectionMinor7376) (Holds.concat sectionMinor7378 sectionMinor7380))) (Holds.concat (Holds.concat (Holds.concat sectionMinor7382 sectionMinor7384) (Holds.concat sectionMinor7386 sectionMinor7388)) (Holds.concat (Holds.concat sectionMinor7390 sectionMinor7392) (Holds.concat sectionMinor7394 sectionMinor7396))))

end Sic4.Anchor.Replay.Roots

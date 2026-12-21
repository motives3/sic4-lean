import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor7398 : Holds checkMinor 7398 7400 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7400 : Holds checkMinor 7400 7402 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7402 : Holds checkMinor 7402 7404 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7404 : Holds checkMinor 7404 7406 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7406 : Holds checkMinor 7406 7408 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7408 : Holds checkMinor 7408 7410 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7410 : Holds checkMinor 7410 7412 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7412 : Holds checkMinor 7412 7414 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7414 : Holds checkMinor 7414 7416 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7416 : Holds checkMinor 7416 7418 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7418 : Holds checkMinor 7418 7420 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7420 : Holds checkMinor 7420 7422 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7422 : Holds checkMinor 7422 7424 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7424 : Holds checkMinor 7424 7426 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7426 : Holds checkMinor 7426 7428 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7428 : Holds checkMinor 7428 7430 :=
  Span.holds (by decide +kernel)

theorem rangeMinor7398 : Holds checkMinor 7398 7430 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor7398 sectionMinor7400) (Holds.concat sectionMinor7402 sectionMinor7404)) (Holds.concat (Holds.concat sectionMinor7406 sectionMinor7408) (Holds.concat sectionMinor7410 sectionMinor7412))) (Holds.concat (Holds.concat (Holds.concat sectionMinor7414 sectionMinor7416) (Holds.concat sectionMinor7418 sectionMinor7420)) (Holds.concat (Holds.concat sectionMinor7422 sectionMinor7424) (Holds.concat sectionMinor7426 sectionMinor7428))))

end Sic4.Anchor.Replay.Roots

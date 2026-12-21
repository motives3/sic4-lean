import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor5382 : Holds checkMinor 5382 5384 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5384 : Holds checkMinor 5384 5386 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5386 : Holds checkMinor 5386 5388 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5388 : Holds checkMinor 5388 5390 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5390 : Holds checkMinor 5390 5392 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5392 : Holds checkMinor 5392 5394 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5394 : Holds checkMinor 5394 5396 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5396 : Holds checkMinor 5396 5398 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5398 : Holds checkMinor 5398 5400 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5400 : Holds checkMinor 5400 5402 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5402 : Holds checkMinor 5402 5404 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5404 : Holds checkMinor 5404 5406 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5406 : Holds checkMinor 5406 5408 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5408 : Holds checkMinor 5408 5410 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5410 : Holds checkMinor 5410 5412 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5412 : Holds checkMinor 5412 5414 :=
  Span.holds (by decide +kernel)

theorem rangeMinor5382 : Holds checkMinor 5382 5414 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor5382 sectionMinor5384) (Holds.concat sectionMinor5386 sectionMinor5388)) (Holds.concat (Holds.concat sectionMinor5390 sectionMinor5392) (Holds.concat sectionMinor5394 sectionMinor5396))) (Holds.concat (Holds.concat (Holds.concat sectionMinor5398 sectionMinor5400) (Holds.concat sectionMinor5402 sectionMinor5404)) (Holds.concat (Holds.concat sectionMinor5406 sectionMinor5408) (Holds.concat sectionMinor5410 sectionMinor5412))))

end Sic4.Anchor.Replay.Roots

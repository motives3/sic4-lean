import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor6406 : Holds checkMinor 6406 6408 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6408 : Holds checkMinor 6408 6410 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6410 : Holds checkMinor 6410 6412 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6412 : Holds checkMinor 6412 6414 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6414 : Holds checkMinor 6414 6416 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6416 : Holds checkMinor 6416 6418 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6418 : Holds checkMinor 6418 6420 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6420 : Holds checkMinor 6420 6422 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6422 : Holds checkMinor 6422 6424 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6424 : Holds checkMinor 6424 6426 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6426 : Holds checkMinor 6426 6428 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6428 : Holds checkMinor 6428 6430 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6430 : Holds checkMinor 6430 6432 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6432 : Holds checkMinor 6432 6434 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6434 : Holds checkMinor 6434 6436 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6436 : Holds checkMinor 6436 6438 :=
  Span.holds (by decide +kernel)

theorem rangeMinor6406 : Holds checkMinor 6406 6438 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor6406 sectionMinor6408) (Holds.concat sectionMinor6410 sectionMinor6412)) (Holds.concat (Holds.concat sectionMinor6414 sectionMinor6416) (Holds.concat sectionMinor6418 sectionMinor6420))) (Holds.concat (Holds.concat (Holds.concat sectionMinor6422 sectionMinor6424) (Holds.concat sectionMinor6426 sectionMinor6428)) (Holds.concat (Holds.concat sectionMinor6430 sectionMinor6432) (Holds.concat sectionMinor6434 sectionMinor6436))))

end Sic4.Anchor.Replay.Roots

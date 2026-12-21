import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor6374 : Holds checkMinor 6374 6376 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6376 : Holds checkMinor 6376 6378 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6378 : Holds checkMinor 6378 6380 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6380 : Holds checkMinor 6380 6382 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6382 : Holds checkMinor 6382 6384 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6384 : Holds checkMinor 6384 6386 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6386 : Holds checkMinor 6386 6388 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6388 : Holds checkMinor 6388 6390 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6390 : Holds checkMinor 6390 6392 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6392 : Holds checkMinor 6392 6394 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6394 : Holds checkMinor 6394 6396 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6396 : Holds checkMinor 6396 6398 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6398 : Holds checkMinor 6398 6400 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6400 : Holds checkMinor 6400 6402 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6402 : Holds checkMinor 6402 6404 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6404 : Holds checkMinor 6404 6406 :=
  Span.holds (by decide +kernel)

theorem rangeMinor6374 : Holds checkMinor 6374 6406 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor6374 sectionMinor6376) (Holds.concat sectionMinor6378 sectionMinor6380)) (Holds.concat (Holds.concat sectionMinor6382 sectionMinor6384) (Holds.concat sectionMinor6386 sectionMinor6388))) (Holds.concat (Holds.concat (Holds.concat sectionMinor6390 sectionMinor6392) (Holds.concat sectionMinor6394 sectionMinor6396)) (Holds.concat (Holds.concat sectionMinor6398 sectionMinor6400) (Holds.concat sectionMinor6402 sectionMinor6404))))

end Sic4.Anchor.Replay.Roots

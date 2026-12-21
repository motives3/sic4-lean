import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor358 : Holds checkMinor 358 360 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor360 : Holds checkMinor 360 362 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor362 : Holds checkMinor 362 364 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor364 : Holds checkMinor 364 366 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor366 : Holds checkMinor 366 368 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor368 : Holds checkMinor 368 370 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor370 : Holds checkMinor 370 372 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor372 : Holds checkMinor 372 374 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor374 : Holds checkMinor 374 376 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor376 : Holds checkMinor 376 378 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor378 : Holds checkMinor 378 380 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor380 : Holds checkMinor 380 382 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor382 : Holds checkMinor 382 384 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor384 : Holds checkMinor 384 386 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor386 : Holds checkMinor 386 388 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor388 : Holds checkMinor 388 390 :=
  Span.holds (by decide +kernel)

theorem rangeMinor358 : Holds checkMinor 358 390 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor358 sectionMinor360) (Holds.concat sectionMinor362 sectionMinor364)) (Holds.concat (Holds.concat sectionMinor366 sectionMinor368) (Holds.concat sectionMinor370 sectionMinor372))) (Holds.concat (Holds.concat (Holds.concat sectionMinor374 sectionMinor376) (Holds.concat sectionMinor378 sectionMinor380)) (Holds.concat (Holds.concat sectionMinor382 sectionMinor384) (Holds.concat sectionMinor386 sectionMinor388))))

end Sic4.Anchor.Replay.Roots

import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor5350 : Holds checkMinor 5350 5352 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5352 : Holds checkMinor 5352 5354 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5354 : Holds checkMinor 5354 5356 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5356 : Holds checkMinor 5356 5358 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5358 : Holds checkMinor 5358 5360 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5360 : Holds checkMinor 5360 5362 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5362 : Holds checkMinor 5362 5364 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5364 : Holds checkMinor 5364 5366 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5366 : Holds checkMinor 5366 5368 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5368 : Holds checkMinor 5368 5370 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5370 : Holds checkMinor 5370 5372 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5372 : Holds checkMinor 5372 5374 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5374 : Holds checkMinor 5374 5376 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5376 : Holds checkMinor 5376 5378 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5378 : Holds checkMinor 5378 5380 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5380 : Holds checkMinor 5380 5382 :=
  Span.holds (by decide +kernel)

theorem rangeMinor5350 : Holds checkMinor 5350 5382 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor5350 sectionMinor5352) (Holds.concat sectionMinor5354 sectionMinor5356)) (Holds.concat (Holds.concat sectionMinor5358 sectionMinor5360) (Holds.concat sectionMinor5362 sectionMinor5364))) (Holds.concat (Holds.concat (Holds.concat sectionMinor5366 sectionMinor5368) (Holds.concat sectionMinor5370 sectionMinor5372)) (Holds.concat (Holds.concat sectionMinor5374 sectionMinor5376) (Holds.concat sectionMinor5378 sectionMinor5380))))

end Sic4.Anchor.Replay.Roots

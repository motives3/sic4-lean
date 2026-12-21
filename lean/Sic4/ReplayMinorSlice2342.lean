import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor2342 : Holds checkMinor 2342 2344 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2344 : Holds checkMinor 2344 2346 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2346 : Holds checkMinor 2346 2348 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2348 : Holds checkMinor 2348 2350 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2350 : Holds checkMinor 2350 2352 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2352 : Holds checkMinor 2352 2354 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2354 : Holds checkMinor 2354 2356 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2356 : Holds checkMinor 2356 2358 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2358 : Holds checkMinor 2358 2360 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2360 : Holds checkMinor 2360 2362 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2362 : Holds checkMinor 2362 2364 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2364 : Holds checkMinor 2364 2366 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2366 : Holds checkMinor 2366 2368 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2368 : Holds checkMinor 2368 2370 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2370 : Holds checkMinor 2370 2372 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2372 : Holds checkMinor 2372 2374 :=
  Span.holds (by decide +kernel)

theorem rangeMinor2342 : Holds checkMinor 2342 2374 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor2342 sectionMinor2344) (Holds.concat sectionMinor2346 sectionMinor2348)) (Holds.concat (Holds.concat sectionMinor2350 sectionMinor2352) (Holds.concat sectionMinor2354 sectionMinor2356))) (Holds.concat (Holds.concat (Holds.concat sectionMinor2358 sectionMinor2360) (Holds.concat sectionMinor2362 sectionMinor2364)) (Holds.concat (Holds.concat sectionMinor2366 sectionMinor2368) (Holds.concat sectionMinor2370 sectionMinor2372))))

end Sic4.Anchor.Replay.Roots

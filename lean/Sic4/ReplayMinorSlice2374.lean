import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor2374 : Holds checkMinor 2374 2376 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2376 : Holds checkMinor 2376 2378 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2378 : Holds checkMinor 2378 2380 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2380 : Holds checkMinor 2380 2382 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2382 : Holds checkMinor 2382 2384 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2384 : Holds checkMinor 2384 2386 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2386 : Holds checkMinor 2386 2388 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2388 : Holds checkMinor 2388 2390 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2390 : Holds checkMinor 2390 2392 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2392 : Holds checkMinor 2392 2394 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2394 : Holds checkMinor 2394 2396 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2396 : Holds checkMinor 2396 2398 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2398 : Holds checkMinor 2398 2400 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2400 : Holds checkMinor 2400 2402 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2402 : Holds checkMinor 2402 2404 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2404 : Holds checkMinor 2404 2406 :=
  Span.holds (by decide +kernel)

theorem rangeMinor2374 : Holds checkMinor 2374 2406 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor2374 sectionMinor2376) (Holds.concat sectionMinor2378 sectionMinor2380)) (Holds.concat (Holds.concat sectionMinor2382 sectionMinor2384) (Holds.concat sectionMinor2386 sectionMinor2388))) (Holds.concat (Holds.concat (Holds.concat sectionMinor2390 sectionMinor2392) (Holds.concat sectionMinor2394 sectionMinor2396)) (Holds.concat (Holds.concat sectionMinor2398 sectionMinor2400) (Holds.concat sectionMinor2402 sectionMinor2404))))

end Sic4.Anchor.Replay.Roots

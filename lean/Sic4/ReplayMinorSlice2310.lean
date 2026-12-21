import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor2310 : Holds checkMinor 2310 2312 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2312 : Holds checkMinor 2312 2314 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2314 : Holds checkMinor 2314 2316 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2316 : Holds checkMinor 2316 2318 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2318 : Holds checkMinor 2318 2320 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2320 : Holds checkMinor 2320 2322 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2322 : Holds checkMinor 2322 2324 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2324 : Holds checkMinor 2324 2326 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2326 : Holds checkMinor 2326 2328 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2328 : Holds checkMinor 2328 2330 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2330 : Holds checkMinor 2330 2332 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2332 : Holds checkMinor 2332 2334 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2334 : Holds checkMinor 2334 2336 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2336 : Holds checkMinor 2336 2338 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2338 : Holds checkMinor 2338 2340 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2340 : Holds checkMinor 2340 2342 :=
  Span.holds (by decide +kernel)

theorem rangeMinor2310 : Holds checkMinor 2310 2342 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor2310 sectionMinor2312) (Holds.concat sectionMinor2314 sectionMinor2316)) (Holds.concat (Holds.concat sectionMinor2318 sectionMinor2320) (Holds.concat sectionMinor2322 sectionMinor2324))) (Holds.concat (Holds.concat (Holds.concat sectionMinor2326 sectionMinor2328) (Holds.concat sectionMinor2330 sectionMinor2332)) (Holds.concat (Holds.concat sectionMinor2334 sectionMinor2336) (Holds.concat sectionMinor2338 sectionMinor2340))))

end Sic4.Anchor.Replay.Roots

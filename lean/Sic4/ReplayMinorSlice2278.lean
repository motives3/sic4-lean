import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor2278 : Holds checkMinor 2278 2280 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2280 : Holds checkMinor 2280 2282 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2282 : Holds checkMinor 2282 2284 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2284 : Holds checkMinor 2284 2286 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2286 : Holds checkMinor 2286 2288 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2288 : Holds checkMinor 2288 2290 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2290 : Holds checkMinor 2290 2292 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2292 : Holds checkMinor 2292 2294 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2294 : Holds checkMinor 2294 2296 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2296 : Holds checkMinor 2296 2298 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2298 : Holds checkMinor 2298 2300 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2300 : Holds checkMinor 2300 2302 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2302 : Holds checkMinor 2302 2304 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2304 : Holds checkMinor 2304 2306 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2306 : Holds checkMinor 2306 2308 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2308 : Holds checkMinor 2308 2310 :=
  Span.holds (by decide +kernel)

theorem rangeMinor2278 : Holds checkMinor 2278 2310 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor2278 sectionMinor2280) (Holds.concat sectionMinor2282 sectionMinor2284)) (Holds.concat (Holds.concat sectionMinor2286 sectionMinor2288) (Holds.concat sectionMinor2290 sectionMinor2292))) (Holds.concat (Holds.concat (Holds.concat sectionMinor2294 sectionMinor2296) (Holds.concat sectionMinor2298 sectionMinor2300)) (Holds.concat (Holds.concat sectionMinor2302 sectionMinor2304) (Holds.concat sectionMinor2306 sectionMinor2308))))

end Sic4.Anchor.Replay.Roots

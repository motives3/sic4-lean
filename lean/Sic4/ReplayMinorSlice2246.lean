import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor2246 : Holds checkMinor 2246 2248 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2248 : Holds checkMinor 2248 2250 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2250 : Holds checkMinor 2250 2252 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2252 : Holds checkMinor 2252 2254 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2254 : Holds checkMinor 2254 2256 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2256 : Holds checkMinor 2256 2258 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2258 : Holds checkMinor 2258 2260 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2260 : Holds checkMinor 2260 2262 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2262 : Holds checkMinor 2262 2264 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2264 : Holds checkMinor 2264 2266 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2266 : Holds checkMinor 2266 2268 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2268 : Holds checkMinor 2268 2270 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2270 : Holds checkMinor 2270 2272 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2272 : Holds checkMinor 2272 2274 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2274 : Holds checkMinor 2274 2276 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2276 : Holds checkMinor 2276 2278 :=
  Span.holds (by decide +kernel)

theorem rangeMinor2246 : Holds checkMinor 2246 2278 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor2246 sectionMinor2248) (Holds.concat sectionMinor2250 sectionMinor2252)) (Holds.concat (Holds.concat sectionMinor2254 sectionMinor2256) (Holds.concat sectionMinor2258 sectionMinor2260))) (Holds.concat (Holds.concat (Holds.concat sectionMinor2262 sectionMinor2264) (Holds.concat sectionMinor2266 sectionMinor2268)) (Holds.concat (Holds.concat sectionMinor2270 sectionMinor2272) (Holds.concat sectionMinor2274 sectionMinor2276))))

end Sic4.Anchor.Replay.Roots

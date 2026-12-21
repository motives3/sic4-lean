import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionQuery2144 : Holds checkQuery 2144 2160 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery2160 : Holds checkQuery 2160 2176 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery2176 : Holds checkQuery 2176 2192 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery2192 : Holds checkQuery 2192 2208 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery2208 : Holds checkQuery 2208 2224 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery2224 : Holds checkQuery 2224 2240 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery2240 : Holds checkQuery 2240 2256 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery2256 : Holds checkQuery 2256 2272 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery2272 : Holds checkQuery 2272 2288 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery2288 : Holds checkQuery 2288 2304 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery2304 : Holds checkQuery 2304 2320 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery2320 : Holds checkQuery 2320 2336 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery2336 : Holds checkQuery 2336 2352 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery2352 : Holds checkQuery 2352 2368 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery2368 : Holds checkQuery 2368 2384 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery2384 : Holds checkQuery 2384 2400 :=
  Span.holds (by decide +kernel)

theorem rangeQuery2144 : Holds checkQuery 2144 2400 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionQuery2144 sectionQuery2160) (Holds.concat sectionQuery2176 sectionQuery2192)) (Holds.concat (Holds.concat sectionQuery2208 sectionQuery2224) (Holds.concat sectionQuery2240 sectionQuery2256))) (Holds.concat (Holds.concat (Holds.concat sectionQuery2272 sectionQuery2288) (Holds.concat sectionQuery2304 sectionQuery2320)) (Holds.concat (Holds.concat sectionQuery2336 sectionQuery2352) (Holds.concat sectionQuery2368 sectionQuery2384))))

end Sic4.Anchor.Replay.Roots

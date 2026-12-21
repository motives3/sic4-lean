import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor2214 : Holds checkMinor 2214 2216 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2216 : Holds checkMinor 2216 2218 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2218 : Holds checkMinor 2218 2220 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2220 : Holds checkMinor 2220 2222 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2222 : Holds checkMinor 2222 2224 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2224 : Holds checkMinor 2224 2226 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2226 : Holds checkMinor 2226 2228 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2228 : Holds checkMinor 2228 2230 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2230 : Holds checkMinor 2230 2232 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2232 : Holds checkMinor 2232 2234 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2234 : Holds checkMinor 2234 2236 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2236 : Holds checkMinor 2236 2238 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2238 : Holds checkMinor 2238 2240 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2240 : Holds checkMinor 2240 2242 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2242 : Holds checkMinor 2242 2244 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2244 : Holds checkMinor 2244 2246 :=
  Span.holds (by decide +kernel)

theorem rangeMinor2214 : Holds checkMinor 2214 2246 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor2214 sectionMinor2216) (Holds.concat sectionMinor2218 sectionMinor2220)) (Holds.concat (Holds.concat sectionMinor2222 sectionMinor2224) (Holds.concat sectionMinor2226 sectionMinor2228))) (Holds.concat (Holds.concat (Holds.concat sectionMinor2230 sectionMinor2232) (Holds.concat sectionMinor2234 sectionMinor2236)) (Holds.concat (Holds.concat sectionMinor2238 sectionMinor2240) (Holds.concat sectionMinor2242 sectionMinor2244))))

end Sic4.Anchor.Replay.Roots

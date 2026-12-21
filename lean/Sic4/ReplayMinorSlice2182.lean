import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor2182 : Holds checkMinor 2182 2184 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2184 : Holds checkMinor 2184 2186 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2186 : Holds checkMinor 2186 2188 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2188 : Holds checkMinor 2188 2190 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2190 : Holds checkMinor 2190 2192 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2192 : Holds checkMinor 2192 2194 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2194 : Holds checkMinor 2194 2196 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2196 : Holds checkMinor 2196 2198 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2198 : Holds checkMinor 2198 2200 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2200 : Holds checkMinor 2200 2202 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2202 : Holds checkMinor 2202 2204 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2204 : Holds checkMinor 2204 2206 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2206 : Holds checkMinor 2206 2208 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2208 : Holds checkMinor 2208 2210 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2210 : Holds checkMinor 2210 2212 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2212 : Holds checkMinor 2212 2214 :=
  Span.holds (by decide +kernel)

theorem rangeMinor2182 : Holds checkMinor 2182 2214 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor2182 sectionMinor2184) (Holds.concat sectionMinor2186 sectionMinor2188)) (Holds.concat (Holds.concat sectionMinor2190 sectionMinor2192) (Holds.concat sectionMinor2194 sectionMinor2196))) (Holds.concat (Holds.concat (Holds.concat sectionMinor2198 sectionMinor2200) (Holds.concat sectionMinor2202 sectionMinor2204)) (Holds.concat (Holds.concat sectionMinor2206 sectionMinor2208) (Holds.concat sectionMinor2210 sectionMinor2212))))

end Sic4.Anchor.Replay.Roots

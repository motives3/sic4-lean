import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor2118 : Holds checkMinor 2118 2120 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2120 : Holds checkMinor 2120 2122 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2122 : Holds checkMinor 2122 2124 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2124 : Holds checkMinor 2124 2126 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2126 : Holds checkMinor 2126 2128 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2128 : Holds checkMinor 2128 2130 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2130 : Holds checkMinor 2130 2132 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2132 : Holds checkMinor 2132 2134 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2134 : Holds checkMinor 2134 2136 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2136 : Holds checkMinor 2136 2138 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2138 : Holds checkMinor 2138 2140 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2140 : Holds checkMinor 2140 2142 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2142 : Holds checkMinor 2142 2144 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2144 : Holds checkMinor 2144 2146 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2146 : Holds checkMinor 2146 2148 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2148 : Holds checkMinor 2148 2150 :=
  Span.holds (by decide +kernel)

theorem rangeMinor2118 : Holds checkMinor 2118 2150 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor2118 sectionMinor2120) (Holds.concat sectionMinor2122 sectionMinor2124)) (Holds.concat (Holds.concat sectionMinor2126 sectionMinor2128) (Holds.concat sectionMinor2130 sectionMinor2132))) (Holds.concat (Holds.concat (Holds.concat sectionMinor2134 sectionMinor2136) (Holds.concat sectionMinor2138 sectionMinor2140)) (Holds.concat (Holds.concat sectionMinor2142 sectionMinor2144) (Holds.concat sectionMinor2146 sectionMinor2148))))

end Sic4.Anchor.Replay.Roots

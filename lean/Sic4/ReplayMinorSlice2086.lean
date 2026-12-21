import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor2086 : Holds checkMinor 2086 2088 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2088 : Holds checkMinor 2088 2090 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2090 : Holds checkMinor 2090 2092 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2092 : Holds checkMinor 2092 2094 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2094 : Holds checkMinor 2094 2096 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2096 : Holds checkMinor 2096 2098 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2098 : Holds checkMinor 2098 2100 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2100 : Holds checkMinor 2100 2102 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2102 : Holds checkMinor 2102 2104 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2104 : Holds checkMinor 2104 2106 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2106 : Holds checkMinor 2106 2108 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2108 : Holds checkMinor 2108 2110 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2110 : Holds checkMinor 2110 2112 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2112 : Holds checkMinor 2112 2114 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2114 : Holds checkMinor 2114 2116 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2116 : Holds checkMinor 2116 2118 :=
  Span.holds (by decide +kernel)

theorem rangeMinor2086 : Holds checkMinor 2086 2118 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor2086 sectionMinor2088) (Holds.concat sectionMinor2090 sectionMinor2092)) (Holds.concat (Holds.concat sectionMinor2094 sectionMinor2096) (Holds.concat sectionMinor2098 sectionMinor2100))) (Holds.concat (Holds.concat (Holds.concat sectionMinor2102 sectionMinor2104) (Holds.concat sectionMinor2106 sectionMinor2108)) (Holds.concat (Holds.concat sectionMinor2110 sectionMinor2112) (Holds.concat sectionMinor2114 sectionMinor2116))))

end Sic4.Anchor.Replay.Roots

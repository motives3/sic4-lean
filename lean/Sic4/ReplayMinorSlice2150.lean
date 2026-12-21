import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor2150 : Holds checkMinor 2150 2152 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2152 : Holds checkMinor 2152 2154 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2154 : Holds checkMinor 2154 2156 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2156 : Holds checkMinor 2156 2158 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2158 : Holds checkMinor 2158 2160 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2160 : Holds checkMinor 2160 2162 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2162 : Holds checkMinor 2162 2164 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2164 : Holds checkMinor 2164 2166 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2166 : Holds checkMinor 2166 2168 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2168 : Holds checkMinor 2168 2170 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2170 : Holds checkMinor 2170 2172 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2172 : Holds checkMinor 2172 2174 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2174 : Holds checkMinor 2174 2176 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2176 : Holds checkMinor 2176 2178 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2178 : Holds checkMinor 2178 2180 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2180 : Holds checkMinor 2180 2182 :=
  Span.holds (by decide +kernel)

theorem rangeMinor2150 : Holds checkMinor 2150 2182 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor2150 sectionMinor2152) (Holds.concat sectionMinor2154 sectionMinor2156)) (Holds.concat (Holds.concat sectionMinor2158 sectionMinor2160) (Holds.concat sectionMinor2162 sectionMinor2164))) (Holds.concat (Holds.concat (Holds.concat sectionMinor2166 sectionMinor2168) (Holds.concat sectionMinor2170 sectionMinor2172)) (Holds.concat (Holds.concat sectionMinor2174 sectionMinor2176) (Holds.concat sectionMinor2178 sectionMinor2180))))

end Sic4.Anchor.Replay.Roots

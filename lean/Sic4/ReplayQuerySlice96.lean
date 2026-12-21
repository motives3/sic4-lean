import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionQuery96 : Holds checkQuery 96 112 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery112 : Holds checkQuery 112 128 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery128 : Holds checkQuery 128 144 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery144 : Holds checkQuery 144 160 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery160 : Holds checkQuery 160 176 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery176 : Holds checkQuery 176 192 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery192 : Holds checkQuery 192 208 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery208 : Holds checkQuery 208 224 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery224 : Holds checkQuery 224 240 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery240 : Holds checkQuery 240 256 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery256 : Holds checkQuery 256 272 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery272 : Holds checkQuery 272 288 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery288 : Holds checkQuery 288 304 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery304 : Holds checkQuery 304 320 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery320 : Holds checkQuery 320 336 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery336 : Holds checkQuery 336 352 :=
  Span.holds (by decide +kernel)

theorem rangeQuery96 : Holds checkQuery 96 352 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionQuery96 sectionQuery112) (Holds.concat sectionQuery128 sectionQuery144)) (Holds.concat (Holds.concat sectionQuery160 sectionQuery176) (Holds.concat sectionQuery192 sectionQuery208))) (Holds.concat (Holds.concat (Holds.concat sectionQuery224 sectionQuery240) (Holds.concat sectionQuery256 sectionQuery272)) (Holds.concat (Holds.concat sectionQuery288 sectionQuery304) (Holds.concat sectionQuery320 sectionQuery336))))

end Sic4.Anchor.Replay.Roots

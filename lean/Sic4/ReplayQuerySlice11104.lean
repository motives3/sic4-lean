import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionQuery11104 : Holds checkQuery 11104 11120 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery11120 : Holds checkQuery 11120 11136 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery11136 : Holds checkQuery 11136 11152 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery11152 : Holds checkQuery 11152 11168 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery11168 : Holds checkQuery 11168 11184 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery11184 : Holds checkQuery 11184 11200 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery11200 : Holds checkQuery 11200 11216 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery11216 : Holds checkQuery 11216 11232 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery11232 : Holds checkQuery 11232 11248 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery11248 : Holds checkQuery 11248 11264 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery11264 : Holds checkQuery 11264 11280 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery11280 : Holds checkQuery 11280 11296 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery11296 : Holds checkQuery 11296 11312 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery11312 : Holds checkQuery 11312 11328 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery11328 : Holds checkQuery 11328 11344 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery11344 : Holds checkQuery 11344 11360 :=
  Span.holds (by decide +kernel)

theorem rangeQuery11104 : Holds checkQuery 11104 11360 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionQuery11104 sectionQuery11120) (Holds.concat sectionQuery11136 sectionQuery11152)) (Holds.concat (Holds.concat sectionQuery11168 sectionQuery11184) (Holds.concat sectionQuery11200 sectionQuery11216))) (Holds.concat (Holds.concat (Holds.concat sectionQuery11232 sectionQuery11248) (Holds.concat sectionQuery11264 sectionQuery11280)) (Holds.concat (Holds.concat sectionQuery11296 sectionQuery11312) (Holds.concat sectionQuery11328 sectionQuery11344))))

end Sic4.Anchor.Replay.Roots

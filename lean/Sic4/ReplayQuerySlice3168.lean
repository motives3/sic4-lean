import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionQuery3168 : Holds checkQuery 3168 3184 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery3184 : Holds checkQuery 3184 3200 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery3200 : Holds checkQuery 3200 3216 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery3216 : Holds checkQuery 3216 3232 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery3232 : Holds checkQuery 3232 3248 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery3248 : Holds checkQuery 3248 3264 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery3264 : Holds checkQuery 3264 3280 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery3280 : Holds checkQuery 3280 3296 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery3296 : Holds checkQuery 3296 3312 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery3312 : Holds checkQuery 3312 3328 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery3328 : Holds checkQuery 3328 3344 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery3344 : Holds checkQuery 3344 3360 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery3360 : Holds checkQuery 3360 3376 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery3376 : Holds checkQuery 3376 3392 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery3392 : Holds checkQuery 3392 3408 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery3408 : Holds checkQuery 3408 3424 :=
  Span.holds (by decide +kernel)

theorem rangeQuery3168 : Holds checkQuery 3168 3424 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionQuery3168 sectionQuery3184) (Holds.concat sectionQuery3200 sectionQuery3216)) (Holds.concat (Holds.concat sectionQuery3232 sectionQuery3248) (Holds.concat sectionQuery3264 sectionQuery3280))) (Holds.concat (Holds.concat (Holds.concat sectionQuery3296 sectionQuery3312) (Holds.concat sectionQuery3328 sectionQuery3344)) (Holds.concat (Holds.concat sectionQuery3360 sectionQuery3376) (Holds.concat sectionQuery3392 sectionQuery3408))))

end Sic4.Anchor.Replay.Roots

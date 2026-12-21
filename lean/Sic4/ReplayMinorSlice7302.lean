import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor7302 : Holds checkMinor 7302 7304 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7304 : Holds checkMinor 7304 7306 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7306 : Holds checkMinor 7306 7308 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7308 : Holds checkMinor 7308 7310 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7310 : Holds checkMinor 7310 7312 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7312 : Holds checkMinor 7312 7314 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7314 : Holds checkMinor 7314 7316 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7316 : Holds checkMinor 7316 7318 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7318 : Holds checkMinor 7318 7320 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7320 : Holds checkMinor 7320 7322 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7322 : Holds checkMinor 7322 7324 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7324 : Holds checkMinor 7324 7326 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7326 : Holds checkMinor 7326 7328 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7328 : Holds checkMinor 7328 7330 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7330 : Holds checkMinor 7330 7332 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7332 : Holds checkMinor 7332 7334 :=
  Span.holds (by decide +kernel)

theorem rangeMinor7302 : Holds checkMinor 7302 7334 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor7302 sectionMinor7304) (Holds.concat sectionMinor7306 sectionMinor7308)) (Holds.concat (Holds.concat sectionMinor7310 sectionMinor7312) (Holds.concat sectionMinor7314 sectionMinor7316))) (Holds.concat (Holds.concat (Holds.concat sectionMinor7318 sectionMinor7320) (Holds.concat sectionMinor7322 sectionMinor7324)) (Holds.concat (Holds.concat sectionMinor7326 sectionMinor7328) (Holds.concat sectionMinor7330 sectionMinor7332))))

end Sic4.Anchor.Replay.Roots

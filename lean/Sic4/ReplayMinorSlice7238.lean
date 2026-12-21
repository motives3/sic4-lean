import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor7238 : Holds checkMinor 7238 7240 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7240 : Holds checkMinor 7240 7242 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7242 : Holds checkMinor 7242 7244 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7244 : Holds checkMinor 7244 7246 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7246 : Holds checkMinor 7246 7248 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7248 : Holds checkMinor 7248 7250 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7250 : Holds checkMinor 7250 7252 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7252 : Holds checkMinor 7252 7254 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7254 : Holds checkMinor 7254 7256 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7256 : Holds checkMinor 7256 7258 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7258 : Holds checkMinor 7258 7260 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7260 : Holds checkMinor 7260 7262 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7262 : Holds checkMinor 7262 7264 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7264 : Holds checkMinor 7264 7266 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7266 : Holds checkMinor 7266 7268 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7268 : Holds checkMinor 7268 7270 :=
  Span.holds (by decide +kernel)

theorem rangeMinor7238 : Holds checkMinor 7238 7270 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor7238 sectionMinor7240) (Holds.concat sectionMinor7242 sectionMinor7244)) (Holds.concat (Holds.concat sectionMinor7246 sectionMinor7248) (Holds.concat sectionMinor7250 sectionMinor7252))) (Holds.concat (Holds.concat (Holds.concat sectionMinor7254 sectionMinor7256) (Holds.concat sectionMinor7258 sectionMinor7260)) (Holds.concat (Holds.concat sectionMinor7262 sectionMinor7264) (Holds.concat sectionMinor7266 sectionMinor7268))))

end Sic4.Anchor.Replay.Roots

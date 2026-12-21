import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor3302 : Holds checkMinor 3302 3304 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3304 : Holds checkMinor 3304 3306 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3306 : Holds checkMinor 3306 3308 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3308 : Holds checkMinor 3308 3310 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3310 : Holds checkMinor 3310 3312 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3312 : Holds checkMinor 3312 3314 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3314 : Holds checkMinor 3314 3316 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3316 : Holds checkMinor 3316 3318 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3318 : Holds checkMinor 3318 3320 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3320 : Holds checkMinor 3320 3322 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3322 : Holds checkMinor 3322 3324 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3324 : Holds checkMinor 3324 3326 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3326 : Holds checkMinor 3326 3328 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3328 : Holds checkMinor 3328 3330 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3330 : Holds checkMinor 3330 3332 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3332 : Holds checkMinor 3332 3334 :=
  Span.holds (by decide +kernel)

theorem rangeMinor3302 : Holds checkMinor 3302 3334 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor3302 sectionMinor3304) (Holds.concat sectionMinor3306 sectionMinor3308)) (Holds.concat (Holds.concat sectionMinor3310 sectionMinor3312) (Holds.concat sectionMinor3314 sectionMinor3316))) (Holds.concat (Holds.concat (Holds.concat sectionMinor3318 sectionMinor3320) (Holds.concat sectionMinor3322 sectionMinor3324)) (Holds.concat (Holds.concat sectionMinor3326 sectionMinor3328) (Holds.concat sectionMinor3330 sectionMinor3332))))

end Sic4.Anchor.Replay.Roots

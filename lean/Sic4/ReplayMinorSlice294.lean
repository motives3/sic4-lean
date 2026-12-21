import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor294 : Holds checkMinor 294 296 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor296 : Holds checkMinor 296 298 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor298 : Holds checkMinor 298 300 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor300 : Holds checkMinor 300 302 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor302 : Holds checkMinor 302 304 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor304 : Holds checkMinor 304 306 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor306 : Holds checkMinor 306 308 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor308 : Holds checkMinor 308 310 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor310 : Holds checkMinor 310 312 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor312 : Holds checkMinor 312 314 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor314 : Holds checkMinor 314 316 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor316 : Holds checkMinor 316 318 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor318 : Holds checkMinor 318 320 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor320 : Holds checkMinor 320 322 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor322 : Holds checkMinor 322 324 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor324 : Holds checkMinor 324 326 :=
  Span.holds (by decide +kernel)

theorem rangeMinor294 : Holds checkMinor 294 326 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor294 sectionMinor296) (Holds.concat sectionMinor298 sectionMinor300)) (Holds.concat (Holds.concat sectionMinor302 sectionMinor304) (Holds.concat sectionMinor306 sectionMinor308))) (Holds.concat (Holds.concat (Holds.concat sectionMinor310 sectionMinor312) (Holds.concat sectionMinor314 sectionMinor316)) (Holds.concat (Holds.concat sectionMinor318 sectionMinor320) (Holds.concat sectionMinor322 sectionMinor324))))

end Sic4.Anchor.Replay.Roots

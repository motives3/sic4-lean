import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor5286 : Holds checkMinor 5286 5288 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5288 : Holds checkMinor 5288 5290 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5290 : Holds checkMinor 5290 5292 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5292 : Holds checkMinor 5292 5294 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5294 : Holds checkMinor 5294 5296 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5296 : Holds checkMinor 5296 5298 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5298 : Holds checkMinor 5298 5300 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5300 : Holds checkMinor 5300 5302 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5302 : Holds checkMinor 5302 5304 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5304 : Holds checkMinor 5304 5306 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5306 : Holds checkMinor 5306 5308 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5308 : Holds checkMinor 5308 5310 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5310 : Holds checkMinor 5310 5312 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5312 : Holds checkMinor 5312 5314 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5314 : Holds checkMinor 5314 5316 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5316 : Holds checkMinor 5316 5318 :=
  Span.holds (by decide +kernel)

theorem rangeMinor5286 : Holds checkMinor 5286 5318 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor5286 sectionMinor5288) (Holds.concat sectionMinor5290 sectionMinor5292)) (Holds.concat (Holds.concat sectionMinor5294 sectionMinor5296) (Holds.concat sectionMinor5298 sectionMinor5300))) (Holds.concat (Holds.concat (Holds.concat sectionMinor5302 sectionMinor5304) (Holds.concat sectionMinor5306 sectionMinor5308)) (Holds.concat (Holds.concat sectionMinor5310 sectionMinor5312) (Holds.concat sectionMinor5314 sectionMinor5316))))

end Sic4.Anchor.Replay.Roots

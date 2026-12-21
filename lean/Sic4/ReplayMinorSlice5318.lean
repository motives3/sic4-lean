import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor5318 : Holds checkMinor 5318 5320 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5320 : Holds checkMinor 5320 5322 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5322 : Holds checkMinor 5322 5324 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5324 : Holds checkMinor 5324 5326 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5326 : Holds checkMinor 5326 5328 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5328 : Holds checkMinor 5328 5330 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5330 : Holds checkMinor 5330 5332 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5332 : Holds checkMinor 5332 5334 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5334 : Holds checkMinor 5334 5336 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5336 : Holds checkMinor 5336 5338 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5338 : Holds checkMinor 5338 5340 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5340 : Holds checkMinor 5340 5342 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5342 : Holds checkMinor 5342 5344 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5344 : Holds checkMinor 5344 5346 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5346 : Holds checkMinor 5346 5348 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5348 : Holds checkMinor 5348 5350 :=
  Span.holds (by decide +kernel)

theorem rangeMinor5318 : Holds checkMinor 5318 5350 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor5318 sectionMinor5320) (Holds.concat sectionMinor5322 sectionMinor5324)) (Holds.concat (Holds.concat sectionMinor5326 sectionMinor5328) (Holds.concat sectionMinor5330 sectionMinor5332))) (Holds.concat (Holds.concat (Holds.concat sectionMinor5334 sectionMinor5336) (Holds.concat sectionMinor5338 sectionMinor5340)) (Holds.concat (Holds.concat sectionMinor5342 sectionMinor5344) (Holds.concat sectionMinor5346 sectionMinor5348))))

end Sic4.Anchor.Replay.Roots

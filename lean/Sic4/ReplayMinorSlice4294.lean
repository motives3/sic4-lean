import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor4294 : Holds checkMinor 4294 4296 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4296 : Holds checkMinor 4296 4298 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4298 : Holds checkMinor 4298 4300 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4300 : Holds checkMinor 4300 4302 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4302 : Holds checkMinor 4302 4304 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4304 : Holds checkMinor 4304 4306 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4306 : Holds checkMinor 4306 4308 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4308 : Holds checkMinor 4308 4310 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4310 : Holds checkMinor 4310 4312 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4312 : Holds checkMinor 4312 4314 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4314 : Holds checkMinor 4314 4316 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4316 : Holds checkMinor 4316 4318 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4318 : Holds checkMinor 4318 4320 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4320 : Holds checkMinor 4320 4322 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4322 : Holds checkMinor 4322 4324 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4324 : Holds checkMinor 4324 4326 :=
  Span.holds (by decide +kernel)

theorem rangeMinor4294 : Holds checkMinor 4294 4326 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor4294 sectionMinor4296) (Holds.concat sectionMinor4298 sectionMinor4300)) (Holds.concat (Holds.concat sectionMinor4302 sectionMinor4304) (Holds.concat sectionMinor4306 sectionMinor4308))) (Holds.concat (Holds.concat (Holds.concat sectionMinor4310 sectionMinor4312) (Holds.concat sectionMinor4314 sectionMinor4316)) (Holds.concat (Holds.concat sectionMinor4318 sectionMinor4320) (Holds.concat sectionMinor4322 sectionMinor4324))))

end Sic4.Anchor.Replay.Roots

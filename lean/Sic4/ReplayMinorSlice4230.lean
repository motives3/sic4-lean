import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor4230 : Holds checkMinor 4230 4232 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4232 : Holds checkMinor 4232 4234 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4234 : Holds checkMinor 4234 4236 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4236 : Holds checkMinor 4236 4238 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4238 : Holds checkMinor 4238 4240 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4240 : Holds checkMinor 4240 4242 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4242 : Holds checkMinor 4242 4244 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4244 : Holds checkMinor 4244 4246 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4246 : Holds checkMinor 4246 4248 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4248 : Holds checkMinor 4248 4250 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4250 : Holds checkMinor 4250 4252 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4252 : Holds checkMinor 4252 4254 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4254 : Holds checkMinor 4254 4256 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4256 : Holds checkMinor 4256 4258 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4258 : Holds checkMinor 4258 4260 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4260 : Holds checkMinor 4260 4262 :=
  Span.holds (by decide +kernel)

theorem rangeMinor4230 : Holds checkMinor 4230 4262 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor4230 sectionMinor4232) (Holds.concat sectionMinor4234 sectionMinor4236)) (Holds.concat (Holds.concat sectionMinor4238 sectionMinor4240) (Holds.concat sectionMinor4242 sectionMinor4244))) (Holds.concat (Holds.concat (Holds.concat sectionMinor4246 sectionMinor4248) (Holds.concat sectionMinor4250 sectionMinor4252)) (Holds.concat (Holds.concat sectionMinor4254 sectionMinor4256) (Holds.concat sectionMinor4258 sectionMinor4260))))

end Sic4.Anchor.Replay.Roots

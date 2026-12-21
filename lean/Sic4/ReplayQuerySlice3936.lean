import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionQuery3936 : Holds checkQuery 3936 3952 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery3952 : Holds checkQuery 3952 3968 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery3968 : Holds checkQuery 3968 3984 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery3984 : Holds checkQuery 3984 4000 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery4000 : Holds checkQuery 4000 4016 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery4016 : Holds checkQuery 4016 4032 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery4032 : Holds checkQuery 4032 4048 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery4048 : Holds checkQuery 4048 4064 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery4064 : Holds checkQuery 4064 4080 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery4080 : Holds checkQuery 4080 4096 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery4096 : Holds checkQuery 4096 4112 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery4112 : Holds checkQuery 4112 4128 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery4128 : Holds checkQuery 4128 4144 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery4144 : Holds checkQuery 4144 4160 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery4160 : Holds checkQuery 4160 4176 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery4176 : Holds checkQuery 4176 4192 :=
  Span.holds (by decide +kernel)

theorem rangeQuery3936 : Holds checkQuery 3936 4192 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionQuery3936 sectionQuery3952) (Holds.concat sectionQuery3968 sectionQuery3984)) (Holds.concat (Holds.concat sectionQuery4000 sectionQuery4016) (Holds.concat sectionQuery4032 sectionQuery4048))) (Holds.concat (Holds.concat (Holds.concat sectionQuery4064 sectionQuery4080) (Holds.concat sectionQuery4096 sectionQuery4112)) (Holds.concat (Holds.concat sectionQuery4128 sectionQuery4144) (Holds.concat sectionQuery4160 sectionQuery4176))))

end Sic4.Anchor.Replay.Roots

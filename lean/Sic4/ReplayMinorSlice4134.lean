import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor4134 : Holds checkMinor 4134 4136 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4136 : Holds checkMinor 4136 4138 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4138 : Holds checkMinor 4138 4140 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4140 : Holds checkMinor 4140 4142 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4142 : Holds checkMinor 4142 4144 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4144 : Holds checkMinor 4144 4146 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4146 : Holds checkMinor 4146 4148 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4148 : Holds checkMinor 4148 4150 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4150 : Holds checkMinor 4150 4152 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4152 : Holds checkMinor 4152 4154 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4154 : Holds checkMinor 4154 4156 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4156 : Holds checkMinor 4156 4158 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4158 : Holds checkMinor 4158 4160 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4160 : Holds checkMinor 4160 4162 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4162 : Holds checkMinor 4162 4164 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4164 : Holds checkMinor 4164 4166 :=
  Span.holds (by decide +kernel)

theorem rangeMinor4134 : Holds checkMinor 4134 4166 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor4134 sectionMinor4136) (Holds.concat sectionMinor4138 sectionMinor4140)) (Holds.concat (Holds.concat sectionMinor4142 sectionMinor4144) (Holds.concat sectionMinor4146 sectionMinor4148))) (Holds.concat (Holds.concat (Holds.concat sectionMinor4150 sectionMinor4152) (Holds.concat sectionMinor4154 sectionMinor4156)) (Holds.concat (Holds.concat sectionMinor4158 sectionMinor4160) (Holds.concat sectionMinor4162 sectionMinor4164))))

end Sic4.Anchor.Replay.Roots

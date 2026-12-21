import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor4070 : Holds checkMinor 4070 4072 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4072 : Holds checkMinor 4072 4074 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4074 : Holds checkMinor 4074 4076 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4076 : Holds checkMinor 4076 4078 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4078 : Holds checkMinor 4078 4080 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4080 : Holds checkMinor 4080 4082 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4082 : Holds checkMinor 4082 4084 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4084 : Holds checkMinor 4084 4086 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4086 : Holds checkMinor 4086 4088 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4088 : Holds checkMinor 4088 4090 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4090 : Holds checkMinor 4090 4092 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4092 : Holds checkMinor 4092 4094 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4094 : Holds checkMinor 4094 4096 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4096 : Holds checkMinor 4096 4098 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4098 : Holds checkMinor 4098 4100 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4100 : Holds checkMinor 4100 4102 :=
  Span.holds (by decide +kernel)

theorem rangeMinor4070 : Holds checkMinor 4070 4102 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor4070 sectionMinor4072) (Holds.concat sectionMinor4074 sectionMinor4076)) (Holds.concat (Holds.concat sectionMinor4078 sectionMinor4080) (Holds.concat sectionMinor4082 sectionMinor4084))) (Holds.concat (Holds.concat (Holds.concat sectionMinor4086 sectionMinor4088) (Holds.concat sectionMinor4090 sectionMinor4092)) (Holds.concat (Holds.concat sectionMinor4094 sectionMinor4096) (Holds.concat sectionMinor4098 sectionMinor4100))))

end Sic4.Anchor.Replay.Roots

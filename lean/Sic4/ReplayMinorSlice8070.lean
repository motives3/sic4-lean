import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor8070 : Holds checkMinor 8070 8072 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor8072 : Holds checkMinor 8072 8074 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor8074 : Holds checkMinor 8074 8076 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor8076 : Holds checkMinor 8076 8078 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor8078 : Holds checkMinor 8078 8080 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor8080 : Holds checkMinor 8080 8082 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor8082 : Holds checkMinor 8082 8084 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor8084 : Holds checkMinor 8084 8086 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor8086 : Holds checkMinor 8086 8088 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor8088 : Holds checkMinor 8088 8090 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor8090 : Holds checkMinor 8090 8092 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor8092 : Holds checkMinor 8092 8094 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor8094 : Holds checkMinor 8094 8096 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor8096 : Holds checkMinor 8096 8098 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor8098 : Holds checkMinor 8098 8100 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor8100 : Holds checkMinor 8100 8102 :=
  Span.holds (by decide +kernel)

theorem rangeMinor8070 : Holds checkMinor 8070 8102 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor8070 sectionMinor8072) (Holds.concat sectionMinor8074 sectionMinor8076)) (Holds.concat (Holds.concat sectionMinor8078 sectionMinor8080) (Holds.concat sectionMinor8082 sectionMinor8084))) (Holds.concat (Holds.concat (Holds.concat sectionMinor8086 sectionMinor8088) (Holds.concat sectionMinor8090 sectionMinor8092)) (Holds.concat (Holds.concat sectionMinor8094 sectionMinor8096) (Holds.concat sectionMinor8098 sectionMinor8100))))

end Sic4.Anchor.Replay.Roots

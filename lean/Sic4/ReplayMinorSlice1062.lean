import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor1062 : Holds checkMinor 1062 1064 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1064 : Holds checkMinor 1064 1066 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1066 : Holds checkMinor 1066 1068 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1068 : Holds checkMinor 1068 1070 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1070 : Holds checkMinor 1070 1072 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1072 : Holds checkMinor 1072 1074 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1074 : Holds checkMinor 1074 1076 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1076 : Holds checkMinor 1076 1078 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1078 : Holds checkMinor 1078 1080 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1080 : Holds checkMinor 1080 1082 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1082 : Holds checkMinor 1082 1084 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1084 : Holds checkMinor 1084 1086 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1086 : Holds checkMinor 1086 1088 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1088 : Holds checkMinor 1088 1090 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1090 : Holds checkMinor 1090 1092 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1092 : Holds checkMinor 1092 1094 :=
  Span.holds (by decide +kernel)

theorem rangeMinor1062 : Holds checkMinor 1062 1094 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor1062 sectionMinor1064) (Holds.concat sectionMinor1066 sectionMinor1068)) (Holds.concat (Holds.concat sectionMinor1070 sectionMinor1072) (Holds.concat sectionMinor1074 sectionMinor1076))) (Holds.concat (Holds.concat (Holds.concat sectionMinor1078 sectionMinor1080) (Holds.concat sectionMinor1082 sectionMinor1084)) (Holds.concat (Holds.concat sectionMinor1086 sectionMinor1088) (Holds.concat sectionMinor1090 sectionMinor1092))))

end Sic4.Anchor.Replay.Roots

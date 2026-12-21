import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor7078 : Holds checkMinor 7078 7080 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7080 : Holds checkMinor 7080 7082 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7082 : Holds checkMinor 7082 7084 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7084 : Holds checkMinor 7084 7086 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7086 : Holds checkMinor 7086 7088 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7088 : Holds checkMinor 7088 7090 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7090 : Holds checkMinor 7090 7092 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7092 : Holds checkMinor 7092 7094 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7094 : Holds checkMinor 7094 7096 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7096 : Holds checkMinor 7096 7098 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7098 : Holds checkMinor 7098 7100 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7100 : Holds checkMinor 7100 7102 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7102 : Holds checkMinor 7102 7104 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7104 : Holds checkMinor 7104 7106 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7106 : Holds checkMinor 7106 7108 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7108 : Holds checkMinor 7108 7110 :=
  Span.holds (by decide +kernel)

theorem rangeMinor7078 : Holds checkMinor 7078 7110 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor7078 sectionMinor7080) (Holds.concat sectionMinor7082 sectionMinor7084)) (Holds.concat (Holds.concat sectionMinor7086 sectionMinor7088) (Holds.concat sectionMinor7090 sectionMinor7092))) (Holds.concat (Holds.concat (Holds.concat sectionMinor7094 sectionMinor7096) (Holds.concat sectionMinor7098 sectionMinor7100)) (Holds.concat (Holds.concat sectionMinor7102 sectionMinor7104) (Holds.concat sectionMinor7106 sectionMinor7108))))

end Sic4.Anchor.Replay.Roots

import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor5062 : Holds checkMinor 5062 5064 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5064 : Holds checkMinor 5064 5066 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5066 : Holds checkMinor 5066 5068 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5068 : Holds checkMinor 5068 5070 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5070 : Holds checkMinor 5070 5072 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5072 : Holds checkMinor 5072 5074 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5074 : Holds checkMinor 5074 5076 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5076 : Holds checkMinor 5076 5078 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5078 : Holds checkMinor 5078 5080 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5080 : Holds checkMinor 5080 5082 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5082 : Holds checkMinor 5082 5084 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5084 : Holds checkMinor 5084 5086 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5086 : Holds checkMinor 5086 5088 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5088 : Holds checkMinor 5088 5090 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5090 : Holds checkMinor 5090 5092 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5092 : Holds checkMinor 5092 5094 :=
  Span.holds (by decide +kernel)

theorem rangeMinor5062 : Holds checkMinor 5062 5094 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor5062 sectionMinor5064) (Holds.concat sectionMinor5066 sectionMinor5068)) (Holds.concat (Holds.concat sectionMinor5070 sectionMinor5072) (Holds.concat sectionMinor5074 sectionMinor5076))) (Holds.concat (Holds.concat (Holds.concat sectionMinor5078 sectionMinor5080) (Holds.concat sectionMinor5082 sectionMinor5084)) (Holds.concat (Holds.concat sectionMinor5086 sectionMinor5088) (Holds.concat sectionMinor5090 sectionMinor5092))))

end Sic4.Anchor.Replay.Roots

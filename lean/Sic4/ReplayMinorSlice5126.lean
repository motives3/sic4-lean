import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor5126 : Holds checkMinor 5126 5128 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5128 : Holds checkMinor 5128 5130 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5130 : Holds checkMinor 5130 5132 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5132 : Holds checkMinor 5132 5134 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5134 : Holds checkMinor 5134 5136 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5136 : Holds checkMinor 5136 5138 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5138 : Holds checkMinor 5138 5140 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5140 : Holds checkMinor 5140 5142 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5142 : Holds checkMinor 5142 5144 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5144 : Holds checkMinor 5144 5146 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5146 : Holds checkMinor 5146 5148 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5148 : Holds checkMinor 5148 5150 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5150 : Holds checkMinor 5150 5152 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5152 : Holds checkMinor 5152 5154 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5154 : Holds checkMinor 5154 5156 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5156 : Holds checkMinor 5156 5158 :=
  Span.holds (by decide +kernel)

theorem rangeMinor5126 : Holds checkMinor 5126 5158 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor5126 sectionMinor5128) (Holds.concat sectionMinor5130 sectionMinor5132)) (Holds.concat (Holds.concat sectionMinor5134 sectionMinor5136) (Holds.concat sectionMinor5138 sectionMinor5140))) (Holds.concat (Holds.concat (Holds.concat sectionMinor5142 sectionMinor5144) (Holds.concat sectionMinor5146 sectionMinor5148)) (Holds.concat (Holds.concat sectionMinor5150 sectionMinor5152) (Holds.concat sectionMinor5154 sectionMinor5156))))

end Sic4.Anchor.Replay.Roots

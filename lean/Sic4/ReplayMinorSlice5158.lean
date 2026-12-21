import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor5158 : Holds checkMinor 5158 5160 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5160 : Holds checkMinor 5160 5162 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5162 : Holds checkMinor 5162 5164 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5164 : Holds checkMinor 5164 5166 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5166 : Holds checkMinor 5166 5168 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5168 : Holds checkMinor 5168 5170 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5170 : Holds checkMinor 5170 5172 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5172 : Holds checkMinor 5172 5174 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5174 : Holds checkMinor 5174 5176 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5176 : Holds checkMinor 5176 5178 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5178 : Holds checkMinor 5178 5180 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5180 : Holds checkMinor 5180 5182 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5182 : Holds checkMinor 5182 5184 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5184 : Holds checkMinor 5184 5186 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5186 : Holds checkMinor 5186 5188 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5188 : Holds checkMinor 5188 5190 :=
  Span.holds (by decide +kernel)

theorem rangeMinor5158 : Holds checkMinor 5158 5190 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor5158 sectionMinor5160) (Holds.concat sectionMinor5162 sectionMinor5164)) (Holds.concat (Holds.concat sectionMinor5166 sectionMinor5168) (Holds.concat sectionMinor5170 sectionMinor5172))) (Holds.concat (Holds.concat (Holds.concat sectionMinor5174 sectionMinor5176) (Holds.concat sectionMinor5178 sectionMinor5180)) (Holds.concat (Holds.concat sectionMinor5182 sectionMinor5184) (Holds.concat sectionMinor5186 sectionMinor5188))))

end Sic4.Anchor.Replay.Roots

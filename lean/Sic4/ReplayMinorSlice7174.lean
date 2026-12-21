import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor7174 : Holds checkMinor 7174 7176 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7176 : Holds checkMinor 7176 7178 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7178 : Holds checkMinor 7178 7180 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7180 : Holds checkMinor 7180 7182 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7182 : Holds checkMinor 7182 7184 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7184 : Holds checkMinor 7184 7186 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7186 : Holds checkMinor 7186 7188 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7188 : Holds checkMinor 7188 7190 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7190 : Holds checkMinor 7190 7192 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7192 : Holds checkMinor 7192 7194 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7194 : Holds checkMinor 7194 7196 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7196 : Holds checkMinor 7196 7198 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7198 : Holds checkMinor 7198 7200 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7200 : Holds checkMinor 7200 7202 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7202 : Holds checkMinor 7202 7204 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7204 : Holds checkMinor 7204 7206 :=
  Span.holds (by decide +kernel)

theorem rangeMinor7174 : Holds checkMinor 7174 7206 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor7174 sectionMinor7176) (Holds.concat sectionMinor7178 sectionMinor7180)) (Holds.concat (Holds.concat sectionMinor7182 sectionMinor7184) (Holds.concat sectionMinor7186 sectionMinor7188))) (Holds.concat (Holds.concat (Holds.concat sectionMinor7190 sectionMinor7192) (Holds.concat sectionMinor7194 sectionMinor7196)) (Holds.concat (Holds.concat sectionMinor7198 sectionMinor7200) (Holds.concat sectionMinor7202 sectionMinor7204))))

end Sic4.Anchor.Replay.Roots

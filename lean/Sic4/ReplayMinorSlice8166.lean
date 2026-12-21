import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor8166 : Holds checkMinor 8166 8168 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor8168 : Holds checkMinor 8168 8170 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor8170 : Holds checkMinor 8170 8172 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor8172 : Holds checkMinor 8172 8174 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor8174 : Holds checkMinor 8174 8176 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor8176 : Holds checkMinor 8176 8178 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor8178 : Holds checkMinor 8178 8180 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor8180 : Holds checkMinor 8180 8182 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor8182 : Holds checkMinor 8182 8184 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor8184 : Holds checkMinor 8184 8186 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor8186 : Holds checkMinor 8186 8188 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor8188 : Holds checkMinor 8188 8190 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor8190 : Holds checkMinor 8190 8192 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor8192 : Holds checkMinor 8192 8194 :=
  Span.holds (by decide +kernel)

theorem rangeMinor8166 : Holds checkMinor 8166 8194 :=
  (Holds.concat (Holds.concat (Holds.concat sectionMinor8166 (Holds.concat sectionMinor8168 sectionMinor8170)) (Holds.concat (Holds.concat sectionMinor8172 sectionMinor8174) (Holds.concat sectionMinor8176 sectionMinor8178))) (Holds.concat (Holds.concat sectionMinor8180 (Holds.concat sectionMinor8182 sectionMinor8184)) (Holds.concat (Holds.concat sectionMinor8186 sectionMinor8188) (Holds.concat sectionMinor8190 sectionMinor8192))))

end Sic4.Anchor.Replay.Roots

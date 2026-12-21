import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor4166 : Holds checkMinor 4166 4168 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4168 : Holds checkMinor 4168 4170 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4170 : Holds checkMinor 4170 4172 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4172 : Holds checkMinor 4172 4174 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4174 : Holds checkMinor 4174 4176 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4176 : Holds checkMinor 4176 4178 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4178 : Holds checkMinor 4178 4180 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4180 : Holds checkMinor 4180 4182 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4182 : Holds checkMinor 4182 4184 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4184 : Holds checkMinor 4184 4186 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4186 : Holds checkMinor 4186 4188 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4188 : Holds checkMinor 4188 4190 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4190 : Holds checkMinor 4190 4192 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4192 : Holds checkMinor 4192 4194 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4194 : Holds checkMinor 4194 4196 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4196 : Holds checkMinor 4196 4198 :=
  Span.holds (by decide +kernel)

theorem rangeMinor4166 : Holds checkMinor 4166 4198 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor4166 sectionMinor4168) (Holds.concat sectionMinor4170 sectionMinor4172)) (Holds.concat (Holds.concat sectionMinor4174 sectionMinor4176) (Holds.concat sectionMinor4178 sectionMinor4180))) (Holds.concat (Holds.concat (Holds.concat sectionMinor4182 sectionMinor4184) (Holds.concat sectionMinor4186 sectionMinor4188)) (Holds.concat (Holds.concat sectionMinor4190 sectionMinor4192) (Holds.concat sectionMinor4194 sectionMinor4196))))

end Sic4.Anchor.Replay.Roots

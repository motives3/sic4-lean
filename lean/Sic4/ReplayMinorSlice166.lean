import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor166 : Holds checkMinor 166 168 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor168 : Holds checkMinor 168 170 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor170 : Holds checkMinor 170 172 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor172 : Holds checkMinor 172 174 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor174 : Holds checkMinor 174 176 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor176 : Holds checkMinor 176 178 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor178 : Holds checkMinor 178 180 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor180 : Holds checkMinor 180 182 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor182 : Holds checkMinor 182 184 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor184 : Holds checkMinor 184 186 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor186 : Holds checkMinor 186 188 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor188 : Holds checkMinor 188 190 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor190 : Holds checkMinor 190 192 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor192 : Holds checkMinor 192 194 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor194 : Holds checkMinor 194 196 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor196 : Holds checkMinor 196 198 :=
  Span.holds (by decide +kernel)

theorem rangeMinor166 : Holds checkMinor 166 198 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor166 sectionMinor168) (Holds.concat sectionMinor170 sectionMinor172)) (Holds.concat (Holds.concat sectionMinor174 sectionMinor176) (Holds.concat sectionMinor178 sectionMinor180))) (Holds.concat (Holds.concat (Holds.concat sectionMinor182 sectionMinor184) (Holds.concat sectionMinor186 sectionMinor188)) (Holds.concat (Holds.concat sectionMinor190 sectionMinor192) (Holds.concat sectionMinor194 sectionMinor196))))

end Sic4.Anchor.Replay.Roots

import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor6182 : Holds checkMinor 6182 6184 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6184 : Holds checkMinor 6184 6186 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6186 : Holds checkMinor 6186 6188 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6188 : Holds checkMinor 6188 6190 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6190 : Holds checkMinor 6190 6192 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6192 : Holds checkMinor 6192 6194 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6194 : Holds checkMinor 6194 6196 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6196 : Holds checkMinor 6196 6198 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6198 : Holds checkMinor 6198 6200 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6200 : Holds checkMinor 6200 6202 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6202 : Holds checkMinor 6202 6204 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6204 : Holds checkMinor 6204 6206 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6206 : Holds checkMinor 6206 6208 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6208 : Holds checkMinor 6208 6210 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6210 : Holds checkMinor 6210 6212 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6212 : Holds checkMinor 6212 6214 :=
  Span.holds (by decide +kernel)

theorem rangeMinor6182 : Holds checkMinor 6182 6214 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor6182 sectionMinor6184) (Holds.concat sectionMinor6186 sectionMinor6188)) (Holds.concat (Holds.concat sectionMinor6190 sectionMinor6192) (Holds.concat sectionMinor6194 sectionMinor6196))) (Holds.concat (Holds.concat (Holds.concat sectionMinor6198 sectionMinor6200) (Holds.concat sectionMinor6202 sectionMinor6204)) (Holds.concat (Holds.concat sectionMinor6206 sectionMinor6208) (Holds.concat sectionMinor6210 sectionMinor6212))))

end Sic4.Anchor.Replay.Roots

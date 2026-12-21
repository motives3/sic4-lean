import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor6246 : Holds checkMinor 6246 6248 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6248 : Holds checkMinor 6248 6250 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6250 : Holds checkMinor 6250 6252 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6252 : Holds checkMinor 6252 6254 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6254 : Holds checkMinor 6254 6256 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6256 : Holds checkMinor 6256 6258 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6258 : Holds checkMinor 6258 6260 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6260 : Holds checkMinor 6260 6262 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6262 : Holds checkMinor 6262 6264 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6264 : Holds checkMinor 6264 6266 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6266 : Holds checkMinor 6266 6268 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6268 : Holds checkMinor 6268 6270 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6270 : Holds checkMinor 6270 6272 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6272 : Holds checkMinor 6272 6274 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6274 : Holds checkMinor 6274 6276 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6276 : Holds checkMinor 6276 6278 :=
  Span.holds (by decide +kernel)

theorem rangeMinor6246 : Holds checkMinor 6246 6278 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor6246 sectionMinor6248) (Holds.concat sectionMinor6250 sectionMinor6252)) (Holds.concat (Holds.concat sectionMinor6254 sectionMinor6256) (Holds.concat sectionMinor6258 sectionMinor6260))) (Holds.concat (Holds.concat (Holds.concat sectionMinor6262 sectionMinor6264) (Holds.concat sectionMinor6266 sectionMinor6268)) (Holds.concat (Holds.concat sectionMinor6270 sectionMinor6272) (Holds.concat sectionMinor6274 sectionMinor6276))))

end Sic4.Anchor.Replay.Roots

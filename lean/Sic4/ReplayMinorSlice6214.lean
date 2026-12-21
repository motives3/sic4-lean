import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor6214 : Holds checkMinor 6214 6216 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6216 : Holds checkMinor 6216 6218 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6218 : Holds checkMinor 6218 6220 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6220 : Holds checkMinor 6220 6222 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6222 : Holds checkMinor 6222 6224 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6224 : Holds checkMinor 6224 6226 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6226 : Holds checkMinor 6226 6228 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6228 : Holds checkMinor 6228 6230 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6230 : Holds checkMinor 6230 6232 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6232 : Holds checkMinor 6232 6234 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6234 : Holds checkMinor 6234 6236 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6236 : Holds checkMinor 6236 6238 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6238 : Holds checkMinor 6238 6240 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6240 : Holds checkMinor 6240 6242 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6242 : Holds checkMinor 6242 6244 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6244 : Holds checkMinor 6244 6246 :=
  Span.holds (by decide +kernel)

theorem rangeMinor6214 : Holds checkMinor 6214 6246 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor6214 sectionMinor6216) (Holds.concat sectionMinor6218 sectionMinor6220)) (Holds.concat (Holds.concat sectionMinor6222 sectionMinor6224) (Holds.concat sectionMinor6226 sectionMinor6228))) (Holds.concat (Holds.concat (Holds.concat sectionMinor6230 sectionMinor6232) (Holds.concat sectionMinor6234 sectionMinor6236)) (Holds.concat (Holds.concat sectionMinor6238 sectionMinor6240) (Holds.concat sectionMinor6242 sectionMinor6244))))

end Sic4.Anchor.Replay.Roots

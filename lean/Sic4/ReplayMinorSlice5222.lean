import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor5222 : Holds checkMinor 5222 5224 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5224 : Holds checkMinor 5224 5226 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5226 : Holds checkMinor 5226 5228 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5228 : Holds checkMinor 5228 5230 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5230 : Holds checkMinor 5230 5232 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5232 : Holds checkMinor 5232 5234 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5234 : Holds checkMinor 5234 5236 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5236 : Holds checkMinor 5236 5238 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5238 : Holds checkMinor 5238 5240 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5240 : Holds checkMinor 5240 5242 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5242 : Holds checkMinor 5242 5244 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5244 : Holds checkMinor 5244 5246 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5246 : Holds checkMinor 5246 5248 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5248 : Holds checkMinor 5248 5250 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5250 : Holds checkMinor 5250 5252 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5252 : Holds checkMinor 5252 5254 :=
  Span.holds (by decide +kernel)

theorem rangeMinor5222 : Holds checkMinor 5222 5254 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor5222 sectionMinor5224) (Holds.concat sectionMinor5226 sectionMinor5228)) (Holds.concat (Holds.concat sectionMinor5230 sectionMinor5232) (Holds.concat sectionMinor5234 sectionMinor5236))) (Holds.concat (Holds.concat (Holds.concat sectionMinor5238 sectionMinor5240) (Holds.concat sectionMinor5242 sectionMinor5244)) (Holds.concat (Holds.concat sectionMinor5246 sectionMinor5248) (Holds.concat sectionMinor5250 sectionMinor5252))))

end Sic4.Anchor.Replay.Roots

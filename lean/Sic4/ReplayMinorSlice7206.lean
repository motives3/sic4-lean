import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor7206 : Holds checkMinor 7206 7208 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7208 : Holds checkMinor 7208 7210 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7210 : Holds checkMinor 7210 7212 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7212 : Holds checkMinor 7212 7214 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7214 : Holds checkMinor 7214 7216 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7216 : Holds checkMinor 7216 7218 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7218 : Holds checkMinor 7218 7220 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7220 : Holds checkMinor 7220 7222 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7222 : Holds checkMinor 7222 7224 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7224 : Holds checkMinor 7224 7226 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7226 : Holds checkMinor 7226 7228 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7228 : Holds checkMinor 7228 7230 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7230 : Holds checkMinor 7230 7232 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7232 : Holds checkMinor 7232 7234 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7234 : Holds checkMinor 7234 7236 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7236 : Holds checkMinor 7236 7238 :=
  Span.holds (by decide +kernel)

theorem rangeMinor7206 : Holds checkMinor 7206 7238 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor7206 sectionMinor7208) (Holds.concat sectionMinor7210 sectionMinor7212)) (Holds.concat (Holds.concat sectionMinor7214 sectionMinor7216) (Holds.concat sectionMinor7218 sectionMinor7220))) (Holds.concat (Holds.concat (Holds.concat sectionMinor7222 sectionMinor7224) (Holds.concat sectionMinor7226 sectionMinor7228)) (Holds.concat (Holds.concat sectionMinor7230 sectionMinor7232) (Holds.concat sectionMinor7234 sectionMinor7236))))

end Sic4.Anchor.Replay.Roots

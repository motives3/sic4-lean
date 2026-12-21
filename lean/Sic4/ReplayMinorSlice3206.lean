import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor3206 : Holds checkMinor 3206 3208 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3208 : Holds checkMinor 3208 3210 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3210 : Holds checkMinor 3210 3212 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3212 : Holds checkMinor 3212 3214 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3214 : Holds checkMinor 3214 3216 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3216 : Holds checkMinor 3216 3218 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3218 : Holds checkMinor 3218 3220 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3220 : Holds checkMinor 3220 3222 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3222 : Holds checkMinor 3222 3224 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3224 : Holds checkMinor 3224 3226 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3226 : Holds checkMinor 3226 3228 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3228 : Holds checkMinor 3228 3230 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3230 : Holds checkMinor 3230 3232 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3232 : Holds checkMinor 3232 3234 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3234 : Holds checkMinor 3234 3236 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3236 : Holds checkMinor 3236 3238 :=
  Span.holds (by decide +kernel)

theorem rangeMinor3206 : Holds checkMinor 3206 3238 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor3206 sectionMinor3208) (Holds.concat sectionMinor3210 sectionMinor3212)) (Holds.concat (Holds.concat sectionMinor3214 sectionMinor3216) (Holds.concat sectionMinor3218 sectionMinor3220))) (Holds.concat (Holds.concat (Holds.concat sectionMinor3222 sectionMinor3224) (Holds.concat sectionMinor3226 sectionMinor3228)) (Holds.concat (Holds.concat sectionMinor3230 sectionMinor3232) (Holds.concat sectionMinor3234 sectionMinor3236))))

end Sic4.Anchor.Replay.Roots

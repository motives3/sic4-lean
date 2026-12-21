import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor3014 : Holds checkMinor 3014 3016 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3016 : Holds checkMinor 3016 3018 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3018 : Holds checkMinor 3018 3020 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3020 : Holds checkMinor 3020 3022 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3022 : Holds checkMinor 3022 3024 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3024 : Holds checkMinor 3024 3026 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3026 : Holds checkMinor 3026 3028 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3028 : Holds checkMinor 3028 3030 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3030 : Holds checkMinor 3030 3032 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3032 : Holds checkMinor 3032 3034 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3034 : Holds checkMinor 3034 3036 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3036 : Holds checkMinor 3036 3038 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3038 : Holds checkMinor 3038 3040 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3040 : Holds checkMinor 3040 3042 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3042 : Holds checkMinor 3042 3044 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3044 : Holds checkMinor 3044 3046 :=
  Span.holds (by decide +kernel)

theorem rangeMinor3014 : Holds checkMinor 3014 3046 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor3014 sectionMinor3016) (Holds.concat sectionMinor3018 sectionMinor3020)) (Holds.concat (Holds.concat sectionMinor3022 sectionMinor3024) (Holds.concat sectionMinor3026 sectionMinor3028))) (Holds.concat (Holds.concat (Holds.concat sectionMinor3030 sectionMinor3032) (Holds.concat sectionMinor3034 sectionMinor3036)) (Holds.concat (Holds.concat sectionMinor3038 sectionMinor3040) (Holds.concat sectionMinor3042 sectionMinor3044))))

end Sic4.Anchor.Replay.Roots

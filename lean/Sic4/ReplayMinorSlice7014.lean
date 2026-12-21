import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor7014 : Holds checkMinor 7014 7016 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7016 : Holds checkMinor 7016 7018 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7018 : Holds checkMinor 7018 7020 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7020 : Holds checkMinor 7020 7022 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7022 : Holds checkMinor 7022 7024 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7024 : Holds checkMinor 7024 7026 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7026 : Holds checkMinor 7026 7028 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7028 : Holds checkMinor 7028 7030 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7030 : Holds checkMinor 7030 7032 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7032 : Holds checkMinor 7032 7034 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7034 : Holds checkMinor 7034 7036 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7036 : Holds checkMinor 7036 7038 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7038 : Holds checkMinor 7038 7040 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7040 : Holds checkMinor 7040 7042 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7042 : Holds checkMinor 7042 7044 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7044 : Holds checkMinor 7044 7046 :=
  Span.holds (by decide +kernel)

theorem rangeMinor7014 : Holds checkMinor 7014 7046 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor7014 sectionMinor7016) (Holds.concat sectionMinor7018 sectionMinor7020)) (Holds.concat (Holds.concat sectionMinor7022 sectionMinor7024) (Holds.concat sectionMinor7026 sectionMinor7028))) (Holds.concat (Holds.concat (Holds.concat sectionMinor7030 sectionMinor7032) (Holds.concat sectionMinor7034 sectionMinor7036)) (Holds.concat (Holds.concat sectionMinor7038 sectionMinor7040) (Holds.concat sectionMinor7042 sectionMinor7044))))

end Sic4.Anchor.Replay.Roots

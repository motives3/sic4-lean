import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor2022 : Holds checkMinor 2022 2024 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2024 : Holds checkMinor 2024 2026 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2026 : Holds checkMinor 2026 2028 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2028 : Holds checkMinor 2028 2030 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2030 : Holds checkMinor 2030 2032 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2032 : Holds checkMinor 2032 2034 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2034 : Holds checkMinor 2034 2036 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2036 : Holds checkMinor 2036 2038 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2038 : Holds checkMinor 2038 2040 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2040 : Holds checkMinor 2040 2042 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2042 : Holds checkMinor 2042 2044 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2044 : Holds checkMinor 2044 2046 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2046 : Holds checkMinor 2046 2048 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2048 : Holds checkMinor 2048 2050 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2050 : Holds checkMinor 2050 2052 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2052 : Holds checkMinor 2052 2054 :=
  Span.holds (by decide +kernel)

theorem rangeMinor2022 : Holds checkMinor 2022 2054 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor2022 sectionMinor2024) (Holds.concat sectionMinor2026 sectionMinor2028)) (Holds.concat (Holds.concat sectionMinor2030 sectionMinor2032) (Holds.concat sectionMinor2034 sectionMinor2036))) (Holds.concat (Holds.concat (Holds.concat sectionMinor2038 sectionMinor2040) (Holds.concat sectionMinor2042 sectionMinor2044)) (Holds.concat (Holds.concat sectionMinor2046 sectionMinor2048) (Holds.concat sectionMinor2050 sectionMinor2052))))

end Sic4.Anchor.Replay.Roots

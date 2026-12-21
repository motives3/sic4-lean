import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor2054 : Holds checkMinor 2054 2056 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2056 : Holds checkMinor 2056 2058 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2058 : Holds checkMinor 2058 2060 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2060 : Holds checkMinor 2060 2062 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2062 : Holds checkMinor 2062 2064 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2064 : Holds checkMinor 2064 2066 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2066 : Holds checkMinor 2066 2068 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2068 : Holds checkMinor 2068 2070 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2070 : Holds checkMinor 2070 2072 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2072 : Holds checkMinor 2072 2074 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2074 : Holds checkMinor 2074 2076 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2076 : Holds checkMinor 2076 2078 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2078 : Holds checkMinor 2078 2080 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2080 : Holds checkMinor 2080 2082 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2082 : Holds checkMinor 2082 2084 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2084 : Holds checkMinor 2084 2086 :=
  Span.holds (by decide +kernel)

theorem rangeMinor2054 : Holds checkMinor 2054 2086 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor2054 sectionMinor2056) (Holds.concat sectionMinor2058 sectionMinor2060)) (Holds.concat (Holds.concat sectionMinor2062 sectionMinor2064) (Holds.concat sectionMinor2066 sectionMinor2068))) (Holds.concat (Holds.concat (Holds.concat sectionMinor2070 sectionMinor2072) (Holds.concat sectionMinor2074 sectionMinor2076)) (Holds.concat (Holds.concat sectionMinor2078 sectionMinor2080) (Holds.concat sectionMinor2082 sectionMinor2084))))

end Sic4.Anchor.Replay.Roots

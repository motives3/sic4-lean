import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor38 : Holds checkMinor 38 40 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor40 : Holds checkMinor 40 42 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor42 : Holds checkMinor 42 44 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor44 : Holds checkMinor 44 46 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor46 : Holds checkMinor 46 48 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor48 : Holds checkMinor 48 50 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor50 : Holds checkMinor 50 52 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor52 : Holds checkMinor 52 54 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor54 : Holds checkMinor 54 56 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor56 : Holds checkMinor 56 58 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor58 : Holds checkMinor 58 60 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor60 : Holds checkMinor 60 62 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor62 : Holds checkMinor 62 64 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor64 : Holds checkMinor 64 66 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor66 : Holds checkMinor 66 68 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor68 : Holds checkMinor 68 70 :=
  Span.holds (by decide +kernel)

theorem rangeMinor38 : Holds checkMinor 38 70 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor38 sectionMinor40) (Holds.concat sectionMinor42 sectionMinor44)) (Holds.concat (Holds.concat sectionMinor46 sectionMinor48) (Holds.concat sectionMinor50 sectionMinor52))) (Holds.concat (Holds.concat (Holds.concat sectionMinor54 sectionMinor56) (Holds.concat sectionMinor58 sectionMinor60)) (Holds.concat (Holds.concat sectionMinor62 sectionMinor64) (Holds.concat sectionMinor66 sectionMinor68))))

end Sic4.Anchor.Replay.Roots

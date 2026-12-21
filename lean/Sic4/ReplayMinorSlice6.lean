import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor6 : Holds checkMinor 6 8 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor8 : Holds checkMinor 8 10 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor10 : Holds checkMinor 10 12 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor12 : Holds checkMinor 12 14 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor14 : Holds checkMinor 14 16 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor16 : Holds checkMinor 16 18 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor18 : Holds checkMinor 18 20 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor20 : Holds checkMinor 20 22 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor22 : Holds checkMinor 22 24 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor24 : Holds checkMinor 24 26 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor26 : Holds checkMinor 26 28 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor28 : Holds checkMinor 28 30 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor30 : Holds checkMinor 30 32 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor32 : Holds checkMinor 32 34 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor34 : Holds checkMinor 34 36 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor36 : Holds checkMinor 36 38 :=
  Span.holds (by decide +kernel)

theorem rangeMinor6 : Holds checkMinor 6 38 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor6 sectionMinor8) (Holds.concat sectionMinor10 sectionMinor12)) (Holds.concat (Holds.concat sectionMinor14 sectionMinor16) (Holds.concat sectionMinor18 sectionMinor20))) (Holds.concat (Holds.concat (Holds.concat sectionMinor22 sectionMinor24) (Holds.concat sectionMinor26 sectionMinor28)) (Holds.concat (Holds.concat sectionMinor30 sectionMinor32) (Holds.concat sectionMinor34 sectionMinor36))))

end Sic4.Anchor.Replay.Roots

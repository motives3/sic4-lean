import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor998 : Holds checkMinor 998 1000 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1000 : Holds checkMinor 1000 1002 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1002 : Holds checkMinor 1002 1004 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1004 : Holds checkMinor 1004 1006 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1006 : Holds checkMinor 1006 1008 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1008 : Holds checkMinor 1008 1010 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1010 : Holds checkMinor 1010 1012 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1012 : Holds checkMinor 1012 1014 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1014 : Holds checkMinor 1014 1016 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1016 : Holds checkMinor 1016 1018 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1018 : Holds checkMinor 1018 1020 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1020 : Holds checkMinor 1020 1022 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1022 : Holds checkMinor 1022 1024 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1024 : Holds checkMinor 1024 1026 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1026 : Holds checkMinor 1026 1028 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1028 : Holds checkMinor 1028 1030 :=
  Span.holds (by decide +kernel)

theorem rangeMinor998 : Holds checkMinor 998 1030 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor998 sectionMinor1000) (Holds.concat sectionMinor1002 sectionMinor1004)) (Holds.concat (Holds.concat sectionMinor1006 sectionMinor1008) (Holds.concat sectionMinor1010 sectionMinor1012))) (Holds.concat (Holds.concat (Holds.concat sectionMinor1014 sectionMinor1016) (Holds.concat sectionMinor1018 sectionMinor1020)) (Holds.concat (Holds.concat sectionMinor1022 sectionMinor1024) (Holds.concat sectionMinor1026 sectionMinor1028))))

end Sic4.Anchor.Replay.Roots

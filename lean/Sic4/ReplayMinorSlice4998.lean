import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor4998 : Holds checkMinor 4998 5000 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5000 : Holds checkMinor 5000 5002 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5002 : Holds checkMinor 5002 5004 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5004 : Holds checkMinor 5004 5006 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5006 : Holds checkMinor 5006 5008 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5008 : Holds checkMinor 5008 5010 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5010 : Holds checkMinor 5010 5012 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5012 : Holds checkMinor 5012 5014 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5014 : Holds checkMinor 5014 5016 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5016 : Holds checkMinor 5016 5018 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5018 : Holds checkMinor 5018 5020 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5020 : Holds checkMinor 5020 5022 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5022 : Holds checkMinor 5022 5024 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5024 : Holds checkMinor 5024 5026 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5026 : Holds checkMinor 5026 5028 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5028 : Holds checkMinor 5028 5030 :=
  Span.holds (by decide +kernel)

theorem rangeMinor4998 : Holds checkMinor 4998 5030 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor4998 sectionMinor5000) (Holds.concat sectionMinor5002 sectionMinor5004)) (Holds.concat (Holds.concat sectionMinor5006 sectionMinor5008) (Holds.concat sectionMinor5010 sectionMinor5012))) (Holds.concat (Holds.concat (Holds.concat sectionMinor5014 sectionMinor5016) (Holds.concat sectionMinor5018 sectionMinor5020)) (Holds.concat (Holds.concat sectionMinor5022 sectionMinor5024) (Holds.concat sectionMinor5026 sectionMinor5028))))

end Sic4.Anchor.Replay.Roots

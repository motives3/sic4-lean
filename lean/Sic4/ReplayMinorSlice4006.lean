import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor4006 : Holds checkMinor 4006 4008 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4008 : Holds checkMinor 4008 4010 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4010 : Holds checkMinor 4010 4012 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4012 : Holds checkMinor 4012 4014 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4014 : Holds checkMinor 4014 4016 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4016 : Holds checkMinor 4016 4018 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4018 : Holds checkMinor 4018 4020 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4020 : Holds checkMinor 4020 4022 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4022 : Holds checkMinor 4022 4024 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4024 : Holds checkMinor 4024 4026 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4026 : Holds checkMinor 4026 4028 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4028 : Holds checkMinor 4028 4030 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4030 : Holds checkMinor 4030 4032 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4032 : Holds checkMinor 4032 4034 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4034 : Holds checkMinor 4034 4036 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4036 : Holds checkMinor 4036 4038 :=
  Span.holds (by decide +kernel)

theorem rangeMinor4006 : Holds checkMinor 4006 4038 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor4006 sectionMinor4008) (Holds.concat sectionMinor4010 sectionMinor4012)) (Holds.concat (Holds.concat sectionMinor4014 sectionMinor4016) (Holds.concat sectionMinor4018 sectionMinor4020))) (Holds.concat (Holds.concat (Holds.concat sectionMinor4022 sectionMinor4024) (Holds.concat sectionMinor4026 sectionMinor4028)) (Holds.concat (Holds.concat sectionMinor4030 sectionMinor4032) (Holds.concat sectionMinor4034 sectionMinor4036))))

end Sic4.Anchor.Replay.Roots

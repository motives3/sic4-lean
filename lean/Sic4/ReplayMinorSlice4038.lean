import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor4038 : Holds checkMinor 4038 4040 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4040 : Holds checkMinor 4040 4042 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4042 : Holds checkMinor 4042 4044 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4044 : Holds checkMinor 4044 4046 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4046 : Holds checkMinor 4046 4048 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4048 : Holds checkMinor 4048 4050 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4050 : Holds checkMinor 4050 4052 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4052 : Holds checkMinor 4052 4054 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4054 : Holds checkMinor 4054 4056 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4056 : Holds checkMinor 4056 4058 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4058 : Holds checkMinor 4058 4060 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4060 : Holds checkMinor 4060 4062 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4062 : Holds checkMinor 4062 4064 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4064 : Holds checkMinor 4064 4066 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4066 : Holds checkMinor 4066 4068 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4068 : Holds checkMinor 4068 4070 :=
  Span.holds (by decide +kernel)

theorem rangeMinor4038 : Holds checkMinor 4038 4070 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor4038 sectionMinor4040) (Holds.concat sectionMinor4042 sectionMinor4044)) (Holds.concat (Holds.concat sectionMinor4046 sectionMinor4048) (Holds.concat sectionMinor4050 sectionMinor4052))) (Holds.concat (Holds.concat (Holds.concat sectionMinor4054 sectionMinor4056) (Holds.concat sectionMinor4058 sectionMinor4060)) (Holds.concat (Holds.concat sectionMinor4062 sectionMinor4064) (Holds.concat sectionMinor4066 sectionMinor4068))))

end Sic4.Anchor.Replay.Roots

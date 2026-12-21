import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor3942 : Holds checkMinor 3942 3944 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3944 : Holds checkMinor 3944 3946 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3946 : Holds checkMinor 3946 3948 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3948 : Holds checkMinor 3948 3950 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3950 : Holds checkMinor 3950 3952 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3952 : Holds checkMinor 3952 3954 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3954 : Holds checkMinor 3954 3956 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3956 : Holds checkMinor 3956 3958 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3958 : Holds checkMinor 3958 3960 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3960 : Holds checkMinor 3960 3962 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3962 : Holds checkMinor 3962 3964 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3964 : Holds checkMinor 3964 3966 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3966 : Holds checkMinor 3966 3968 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3968 : Holds checkMinor 3968 3970 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3970 : Holds checkMinor 3970 3972 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3972 : Holds checkMinor 3972 3974 :=
  Span.holds (by decide +kernel)

theorem rangeMinor3942 : Holds checkMinor 3942 3974 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor3942 sectionMinor3944) (Holds.concat sectionMinor3946 sectionMinor3948)) (Holds.concat (Holds.concat sectionMinor3950 sectionMinor3952) (Holds.concat sectionMinor3954 sectionMinor3956))) (Holds.concat (Holds.concat (Holds.concat sectionMinor3958 sectionMinor3960) (Holds.concat sectionMinor3962 sectionMinor3964)) (Holds.concat (Holds.concat sectionMinor3966 sectionMinor3968) (Holds.concat sectionMinor3970 sectionMinor3972))))

end Sic4.Anchor.Replay.Roots

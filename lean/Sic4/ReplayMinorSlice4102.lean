import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor4102 : Holds checkMinor 4102 4104 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4104 : Holds checkMinor 4104 4106 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4106 : Holds checkMinor 4106 4108 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4108 : Holds checkMinor 4108 4110 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4110 : Holds checkMinor 4110 4112 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4112 : Holds checkMinor 4112 4114 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4114 : Holds checkMinor 4114 4116 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4116 : Holds checkMinor 4116 4118 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4118 : Holds checkMinor 4118 4120 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4120 : Holds checkMinor 4120 4122 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4122 : Holds checkMinor 4122 4124 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4124 : Holds checkMinor 4124 4126 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4126 : Holds checkMinor 4126 4128 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4128 : Holds checkMinor 4128 4130 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4130 : Holds checkMinor 4130 4132 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4132 : Holds checkMinor 4132 4134 :=
  Span.holds (by decide +kernel)

theorem rangeMinor4102 : Holds checkMinor 4102 4134 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor4102 sectionMinor4104) (Holds.concat sectionMinor4106 sectionMinor4108)) (Holds.concat (Holds.concat sectionMinor4110 sectionMinor4112) (Holds.concat sectionMinor4114 sectionMinor4116))) (Holds.concat (Holds.concat (Holds.concat sectionMinor4118 sectionMinor4120) (Holds.concat sectionMinor4122 sectionMinor4124)) (Holds.concat (Holds.concat sectionMinor4126 sectionMinor4128) (Holds.concat sectionMinor4130 sectionMinor4132))))

end Sic4.Anchor.Replay.Roots

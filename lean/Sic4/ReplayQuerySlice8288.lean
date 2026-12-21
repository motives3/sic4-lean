import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionQuery8288 : Holds checkQuery 8288 8304 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery8304 : Holds checkQuery 8304 8320 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery8320 : Holds checkQuery 8320 8336 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery8336 : Holds checkQuery 8336 8352 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery8352 : Holds checkQuery 8352 8368 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery8368 : Holds checkQuery 8368 8384 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery8384 : Holds checkQuery 8384 8400 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery8400 : Holds checkQuery 8400 8416 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery8416 : Holds checkQuery 8416 8432 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery8432 : Holds checkQuery 8432 8448 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery8448 : Holds checkQuery 8448 8464 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery8464 : Holds checkQuery 8464 8480 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery8480 : Holds checkQuery 8480 8496 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery8496 : Holds checkQuery 8496 8512 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery8512 : Holds checkQuery 8512 8528 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery8528 : Holds checkQuery 8528 8544 :=
  Span.holds (by decide +kernel)

theorem rangeQuery8288 : Holds checkQuery 8288 8544 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionQuery8288 sectionQuery8304) (Holds.concat sectionQuery8320 sectionQuery8336)) (Holds.concat (Holds.concat sectionQuery8352 sectionQuery8368) (Holds.concat sectionQuery8384 sectionQuery8400))) (Holds.concat (Holds.concat (Holds.concat sectionQuery8416 sectionQuery8432) (Holds.concat sectionQuery8448 sectionQuery8464)) (Holds.concat (Holds.concat sectionQuery8480 sectionQuery8496) (Holds.concat sectionQuery8512 sectionQuery8528))))

end Sic4.Anchor.Replay.Roots

import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionQuery9312 : Holds checkQuery 9312 9328 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery9328 : Holds checkQuery 9328 9344 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery9344 : Holds checkQuery 9344 9360 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery9360 : Holds checkQuery 9360 9376 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery9376 : Holds checkQuery 9376 9392 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery9392 : Holds checkQuery 9392 9408 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery9408 : Holds checkQuery 9408 9424 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery9424 : Holds checkQuery 9424 9440 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery9440 : Holds checkQuery 9440 9456 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery9456 : Holds checkQuery 9456 9472 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery9472 : Holds checkQuery 9472 9488 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery9488 : Holds checkQuery 9488 9504 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery9504 : Holds checkQuery 9504 9520 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery9520 : Holds checkQuery 9520 9536 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery9536 : Holds checkQuery 9536 9552 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery9552 : Holds checkQuery 9552 9568 :=
  Span.holds (by decide +kernel)

theorem rangeQuery9312 : Holds checkQuery 9312 9568 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionQuery9312 sectionQuery9328) (Holds.concat sectionQuery9344 sectionQuery9360)) (Holds.concat (Holds.concat sectionQuery9376 sectionQuery9392) (Holds.concat sectionQuery9408 sectionQuery9424))) (Holds.concat (Holds.concat (Holds.concat sectionQuery9440 sectionQuery9456) (Holds.concat sectionQuery9472 sectionQuery9488)) (Holds.concat (Holds.concat sectionQuery9504 sectionQuery9520) (Holds.concat sectionQuery9536 sectionQuery9552))))

end Sic4.Anchor.Replay.Roots

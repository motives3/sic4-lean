import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionQuery6240 : Holds checkQuery 6240 6256 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery6256 : Holds checkQuery 6256 6272 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery6272 : Holds checkQuery 6272 6288 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery6288 : Holds checkQuery 6288 6304 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery6304 : Holds checkQuery 6304 6320 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery6320 : Holds checkQuery 6320 6336 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery6336 : Holds checkQuery 6336 6352 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery6352 : Holds checkQuery 6352 6368 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery6368 : Holds checkQuery 6368 6384 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery6384 : Holds checkQuery 6384 6400 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery6400 : Holds checkQuery 6400 6416 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery6416 : Holds checkQuery 6416 6432 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery6432 : Holds checkQuery 6432 6448 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery6448 : Holds checkQuery 6448 6464 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery6464 : Holds checkQuery 6464 6480 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery6480 : Holds checkQuery 6480 6496 :=
  Span.holds (by decide +kernel)

theorem rangeQuery6240 : Holds checkQuery 6240 6496 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionQuery6240 sectionQuery6256) (Holds.concat sectionQuery6272 sectionQuery6288)) (Holds.concat (Holds.concat sectionQuery6304 sectionQuery6320) (Holds.concat sectionQuery6336 sectionQuery6352))) (Holds.concat (Holds.concat (Holds.concat sectionQuery6368 sectionQuery6384) (Holds.concat sectionQuery6400 sectionQuery6416)) (Holds.concat (Holds.concat sectionQuery6432 sectionQuery6448) (Holds.concat sectionQuery6464 sectionQuery6480))))

end Sic4.Anchor.Replay.Roots

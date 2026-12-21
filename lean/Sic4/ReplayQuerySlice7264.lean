import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionQuery7264 : Holds checkQuery 7264 7280 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery7280 : Holds checkQuery 7280 7296 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery7296 : Holds checkQuery 7296 7312 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery7312 : Holds checkQuery 7312 7328 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery7328 : Holds checkQuery 7328 7344 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery7344 : Holds checkQuery 7344 7360 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery7360 : Holds checkQuery 7360 7376 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery7376 : Holds checkQuery 7376 7392 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery7392 : Holds checkQuery 7392 7408 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery7408 : Holds checkQuery 7408 7424 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery7424 : Holds checkQuery 7424 7440 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery7440 : Holds checkQuery 7440 7456 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery7456 : Holds checkQuery 7456 7472 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery7472 : Holds checkQuery 7472 7488 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery7488 : Holds checkQuery 7488 7504 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery7504 : Holds checkQuery 7504 7520 :=
  Span.holds (by decide +kernel)

theorem rangeQuery7264 : Holds checkQuery 7264 7520 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionQuery7264 sectionQuery7280) (Holds.concat sectionQuery7296 sectionQuery7312)) (Holds.concat (Holds.concat sectionQuery7328 sectionQuery7344) (Holds.concat sectionQuery7360 sectionQuery7376))) (Holds.concat (Holds.concat (Holds.concat sectionQuery7392 sectionQuery7408) (Holds.concat sectionQuery7424 sectionQuery7440)) (Holds.concat (Holds.concat sectionQuery7456 sectionQuery7472) (Holds.concat sectionQuery7488 sectionQuery7504))))

end Sic4.Anchor.Replay.Roots

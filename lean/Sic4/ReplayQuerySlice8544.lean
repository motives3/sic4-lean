import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionQuery8544 : Holds checkQuery 8544 8560 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery8560 : Holds checkQuery 8560 8576 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery8576 : Holds checkQuery 8576 8592 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery8592 : Holds checkQuery 8592 8608 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery8608 : Holds checkQuery 8608 8624 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery8624 : Holds checkQuery 8624 8640 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery8640 : Holds checkQuery 8640 8656 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery8656 : Holds checkQuery 8656 8672 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery8672 : Holds checkQuery 8672 8688 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery8688 : Holds checkQuery 8688 8704 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery8704 : Holds checkQuery 8704 8720 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery8720 : Holds checkQuery 8720 8736 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery8736 : Holds checkQuery 8736 8752 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery8752 : Holds checkQuery 8752 8768 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery8768 : Holds checkQuery 8768 8784 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery8784 : Holds checkQuery 8784 8800 :=
  Span.holds (by decide +kernel)

theorem rangeQuery8544 : Holds checkQuery 8544 8800 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionQuery8544 sectionQuery8560) (Holds.concat sectionQuery8576 sectionQuery8592)) (Holds.concat (Holds.concat sectionQuery8608 sectionQuery8624) (Holds.concat sectionQuery8640 sectionQuery8656))) (Holds.concat (Holds.concat (Holds.concat sectionQuery8672 sectionQuery8688) (Holds.concat sectionQuery8704 sectionQuery8720)) (Holds.concat (Holds.concat sectionQuery8736 sectionQuery8752) (Holds.concat sectionQuery8768 sectionQuery8784))))

end Sic4.Anchor.Replay.Roots

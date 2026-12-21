import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionQuery9056 : Holds checkQuery 9056 9072 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery9072 : Holds checkQuery 9072 9088 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery9088 : Holds checkQuery 9088 9104 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery9104 : Holds checkQuery 9104 9120 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery9120 : Holds checkQuery 9120 9136 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery9136 : Holds checkQuery 9136 9152 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery9152 : Holds checkQuery 9152 9168 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery9168 : Holds checkQuery 9168 9184 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery9184 : Holds checkQuery 9184 9200 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery9200 : Holds checkQuery 9200 9216 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery9216 : Holds checkQuery 9216 9232 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery9232 : Holds checkQuery 9232 9248 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery9248 : Holds checkQuery 9248 9264 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery9264 : Holds checkQuery 9264 9280 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery9280 : Holds checkQuery 9280 9296 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery9296 : Holds checkQuery 9296 9312 :=
  Span.holds (by decide +kernel)

theorem rangeQuery9056 : Holds checkQuery 9056 9312 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionQuery9056 sectionQuery9072) (Holds.concat sectionQuery9088 sectionQuery9104)) (Holds.concat (Holds.concat sectionQuery9120 sectionQuery9136) (Holds.concat sectionQuery9152 sectionQuery9168))) (Holds.concat (Holds.concat (Holds.concat sectionQuery9184 sectionQuery9200) (Holds.concat sectionQuery9216 sectionQuery9232)) (Holds.concat (Holds.concat sectionQuery9248 sectionQuery9264) (Holds.concat sectionQuery9280 sectionQuery9296))))

end Sic4.Anchor.Replay.Roots

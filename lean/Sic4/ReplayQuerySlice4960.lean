import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionQuery4960 : Holds checkQuery 4960 4976 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery4976 : Holds checkQuery 4976 4992 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery4992 : Holds checkQuery 4992 5008 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery5008 : Holds checkQuery 5008 5024 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery5024 : Holds checkQuery 5024 5040 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery5040 : Holds checkQuery 5040 5056 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery5056 : Holds checkQuery 5056 5072 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery5072 : Holds checkQuery 5072 5088 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery5088 : Holds checkQuery 5088 5104 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery5104 : Holds checkQuery 5104 5120 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery5120 : Holds checkQuery 5120 5136 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery5136 : Holds checkQuery 5136 5152 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery5152 : Holds checkQuery 5152 5168 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery5168 : Holds checkQuery 5168 5184 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery5184 : Holds checkQuery 5184 5200 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery5200 : Holds checkQuery 5200 5216 :=
  Span.holds (by decide +kernel)

theorem rangeQuery4960 : Holds checkQuery 4960 5216 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionQuery4960 sectionQuery4976) (Holds.concat sectionQuery4992 sectionQuery5008)) (Holds.concat (Holds.concat sectionQuery5024 sectionQuery5040) (Holds.concat sectionQuery5056 sectionQuery5072))) (Holds.concat (Holds.concat (Holds.concat sectionQuery5088 sectionQuery5104) (Holds.concat sectionQuery5120 sectionQuery5136)) (Holds.concat (Holds.concat sectionQuery5152 sectionQuery5168) (Holds.concat sectionQuery5184 sectionQuery5200))))

end Sic4.Anchor.Replay.Roots

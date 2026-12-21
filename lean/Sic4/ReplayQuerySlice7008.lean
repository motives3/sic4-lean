import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionQuery7008 : Holds checkQuery 7008 7024 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery7024 : Holds checkQuery 7024 7040 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery7040 : Holds checkQuery 7040 7056 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery7056 : Holds checkQuery 7056 7072 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery7072 : Holds checkQuery 7072 7088 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery7088 : Holds checkQuery 7088 7104 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery7104 : Holds checkQuery 7104 7120 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery7120 : Holds checkQuery 7120 7136 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery7136 : Holds checkQuery 7136 7152 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery7152 : Holds checkQuery 7152 7168 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery7168 : Holds checkQuery 7168 7184 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery7184 : Holds checkQuery 7184 7200 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery7200 : Holds checkQuery 7200 7216 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery7216 : Holds checkQuery 7216 7232 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery7232 : Holds checkQuery 7232 7248 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery7248 : Holds checkQuery 7248 7264 :=
  Span.holds (by decide +kernel)

theorem rangeQuery7008 : Holds checkQuery 7008 7264 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionQuery7008 sectionQuery7024) (Holds.concat sectionQuery7040 sectionQuery7056)) (Holds.concat (Holds.concat sectionQuery7072 sectionQuery7088) (Holds.concat sectionQuery7104 sectionQuery7120))) (Holds.concat (Holds.concat (Holds.concat sectionQuery7136 sectionQuery7152) (Holds.concat sectionQuery7168 sectionQuery7184)) (Holds.concat (Holds.concat sectionQuery7200 sectionQuery7216) (Holds.concat sectionQuery7232 sectionQuery7248))))

end Sic4.Anchor.Replay.Roots

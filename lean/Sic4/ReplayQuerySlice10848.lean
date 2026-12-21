import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionQuery10848 : Holds checkQuery 10848 10864 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery10864 : Holds checkQuery 10864 10880 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery10880 : Holds checkQuery 10880 10896 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery10896 : Holds checkQuery 10896 10912 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery10912 : Holds checkQuery 10912 10928 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery10928 : Holds checkQuery 10928 10944 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery10944 : Holds checkQuery 10944 10960 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery10960 : Holds checkQuery 10960 10976 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery10976 : Holds checkQuery 10976 10992 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery10992 : Holds checkQuery 10992 11008 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery11008 : Holds checkQuery 11008 11024 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery11024 : Holds checkQuery 11024 11040 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery11040 : Holds checkQuery 11040 11056 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery11056 : Holds checkQuery 11056 11072 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery11072 : Holds checkQuery 11072 11088 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery11088 : Holds checkQuery 11088 11104 :=
  Span.holds (by decide +kernel)

theorem rangeQuery10848 : Holds checkQuery 10848 11104 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionQuery10848 sectionQuery10864) (Holds.concat sectionQuery10880 sectionQuery10896)) (Holds.concat (Holds.concat sectionQuery10912 sectionQuery10928) (Holds.concat sectionQuery10944 sectionQuery10960))) (Holds.concat (Holds.concat (Holds.concat sectionQuery10976 sectionQuery10992) (Holds.concat sectionQuery11008 sectionQuery11024)) (Holds.concat (Holds.concat sectionQuery11040 sectionQuery11056) (Holds.concat sectionQuery11072 sectionQuery11088))))

end Sic4.Anchor.Replay.Roots

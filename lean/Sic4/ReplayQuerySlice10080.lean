import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionQuery10080 : Holds checkQuery 10080 10096 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery10096 : Holds checkQuery 10096 10112 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery10112 : Holds checkQuery 10112 10128 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery10128 : Holds checkQuery 10128 10144 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery10144 : Holds checkQuery 10144 10160 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery10160 : Holds checkQuery 10160 10176 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery10176 : Holds checkQuery 10176 10192 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery10192 : Holds checkQuery 10192 10208 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery10208 : Holds checkQuery 10208 10224 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery10224 : Holds checkQuery 10224 10240 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery10240 : Holds checkQuery 10240 10256 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery10256 : Holds checkQuery 10256 10272 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery10272 : Holds checkQuery 10272 10288 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery10288 : Holds checkQuery 10288 10304 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery10304 : Holds checkQuery 10304 10320 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery10320 : Holds checkQuery 10320 10336 :=
  Span.holds (by decide +kernel)

theorem rangeQuery10080 : Holds checkQuery 10080 10336 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionQuery10080 sectionQuery10096) (Holds.concat sectionQuery10112 sectionQuery10128)) (Holds.concat (Holds.concat sectionQuery10144 sectionQuery10160) (Holds.concat sectionQuery10176 sectionQuery10192))) (Holds.concat (Holds.concat (Holds.concat sectionQuery10208 sectionQuery10224) (Holds.concat sectionQuery10240 sectionQuery10256)) (Holds.concat (Holds.concat sectionQuery10272 sectionQuery10288) (Holds.concat sectionQuery10304 sectionQuery10320))))

end Sic4.Anchor.Replay.Roots

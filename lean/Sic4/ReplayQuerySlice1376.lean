import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionQuery1376 : Holds checkQuery 1376 1392 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery1392 : Holds checkQuery 1392 1408 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery1408 : Holds checkQuery 1408 1424 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery1424 : Holds checkQuery 1424 1440 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery1440 : Holds checkQuery 1440 1456 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery1456 : Holds checkQuery 1456 1472 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery1472 : Holds checkQuery 1472 1488 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery1488 : Holds checkQuery 1488 1504 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery1504 : Holds checkQuery 1504 1520 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery1520 : Holds checkQuery 1520 1536 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery1536 : Holds checkQuery 1536 1552 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery1552 : Holds checkQuery 1552 1568 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery1568 : Holds checkQuery 1568 1584 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery1584 : Holds checkQuery 1584 1600 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery1600 : Holds checkQuery 1600 1616 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery1616 : Holds checkQuery 1616 1632 :=
  Span.holds (by decide +kernel)

theorem rangeQuery1376 : Holds checkQuery 1376 1632 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionQuery1376 sectionQuery1392) (Holds.concat sectionQuery1408 sectionQuery1424)) (Holds.concat (Holds.concat sectionQuery1440 sectionQuery1456) (Holds.concat sectionQuery1472 sectionQuery1488))) (Holds.concat (Holds.concat (Holds.concat sectionQuery1504 sectionQuery1520) (Holds.concat sectionQuery1536 sectionQuery1552)) (Holds.concat (Holds.concat sectionQuery1568 sectionQuery1584) (Holds.concat sectionQuery1600 sectionQuery1616))))

end Sic4.Anchor.Replay.Roots

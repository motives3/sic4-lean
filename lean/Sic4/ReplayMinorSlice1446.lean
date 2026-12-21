import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor1446 : Holds checkMinor 1446 1448 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1448 : Holds checkMinor 1448 1450 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1450 : Holds checkMinor 1450 1452 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1452 : Holds checkMinor 1452 1454 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1454 : Holds checkMinor 1454 1456 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1456 : Holds checkMinor 1456 1458 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1458 : Holds checkMinor 1458 1460 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1460 : Holds checkMinor 1460 1462 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1462 : Holds checkMinor 1462 1464 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1464 : Holds checkMinor 1464 1466 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1466 : Holds checkMinor 1466 1468 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1468 : Holds checkMinor 1468 1470 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1470 : Holds checkMinor 1470 1472 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1472 : Holds checkMinor 1472 1474 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1474 : Holds checkMinor 1474 1476 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1476 : Holds checkMinor 1476 1478 :=
  Span.holds (by decide +kernel)

theorem rangeMinor1446 : Holds checkMinor 1446 1478 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor1446 sectionMinor1448) (Holds.concat sectionMinor1450 sectionMinor1452)) (Holds.concat (Holds.concat sectionMinor1454 sectionMinor1456) (Holds.concat sectionMinor1458 sectionMinor1460))) (Holds.concat (Holds.concat (Holds.concat sectionMinor1462 sectionMinor1464) (Holds.concat sectionMinor1466 sectionMinor1468)) (Holds.concat (Holds.concat sectionMinor1470 sectionMinor1472) (Holds.concat sectionMinor1474 sectionMinor1476))))

end Sic4.Anchor.Replay.Roots

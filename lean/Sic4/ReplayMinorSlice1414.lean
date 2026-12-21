import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor1414 : Holds checkMinor 1414 1416 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1416 : Holds checkMinor 1416 1418 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1418 : Holds checkMinor 1418 1420 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1420 : Holds checkMinor 1420 1422 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1422 : Holds checkMinor 1422 1424 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1424 : Holds checkMinor 1424 1426 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1426 : Holds checkMinor 1426 1428 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1428 : Holds checkMinor 1428 1430 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1430 : Holds checkMinor 1430 1432 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1432 : Holds checkMinor 1432 1434 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1434 : Holds checkMinor 1434 1436 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1436 : Holds checkMinor 1436 1438 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1438 : Holds checkMinor 1438 1440 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1440 : Holds checkMinor 1440 1442 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1442 : Holds checkMinor 1442 1444 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1444 : Holds checkMinor 1444 1446 :=
  Span.holds (by decide +kernel)

theorem rangeMinor1414 : Holds checkMinor 1414 1446 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor1414 sectionMinor1416) (Holds.concat sectionMinor1418 sectionMinor1420)) (Holds.concat (Holds.concat sectionMinor1422 sectionMinor1424) (Holds.concat sectionMinor1426 sectionMinor1428))) (Holds.concat (Holds.concat (Holds.concat sectionMinor1430 sectionMinor1432) (Holds.concat sectionMinor1434 sectionMinor1436)) (Holds.concat (Holds.concat sectionMinor1438 sectionMinor1440) (Holds.concat sectionMinor1442 sectionMinor1444))))

end Sic4.Anchor.Replay.Roots

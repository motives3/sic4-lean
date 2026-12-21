import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor1318 : Holds checkMinor 1318 1320 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1320 : Holds checkMinor 1320 1322 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1322 : Holds checkMinor 1322 1324 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1324 : Holds checkMinor 1324 1326 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1326 : Holds checkMinor 1326 1328 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1328 : Holds checkMinor 1328 1330 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1330 : Holds checkMinor 1330 1332 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1332 : Holds checkMinor 1332 1334 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1334 : Holds checkMinor 1334 1336 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1336 : Holds checkMinor 1336 1338 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1338 : Holds checkMinor 1338 1340 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1340 : Holds checkMinor 1340 1342 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1342 : Holds checkMinor 1342 1344 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1344 : Holds checkMinor 1344 1346 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1346 : Holds checkMinor 1346 1348 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1348 : Holds checkMinor 1348 1350 :=
  Span.holds (by decide +kernel)

theorem rangeMinor1318 : Holds checkMinor 1318 1350 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor1318 sectionMinor1320) (Holds.concat sectionMinor1322 sectionMinor1324)) (Holds.concat (Holds.concat sectionMinor1326 sectionMinor1328) (Holds.concat sectionMinor1330 sectionMinor1332))) (Holds.concat (Holds.concat (Holds.concat sectionMinor1334 sectionMinor1336) (Holds.concat sectionMinor1338 sectionMinor1340)) (Holds.concat (Holds.concat sectionMinor1342 sectionMinor1344) (Holds.concat sectionMinor1346 sectionMinor1348))))

end Sic4.Anchor.Replay.Roots

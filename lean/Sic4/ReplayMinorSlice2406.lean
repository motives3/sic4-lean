import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor2406 : Holds checkMinor 2406 2408 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2408 : Holds checkMinor 2408 2410 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2410 : Holds checkMinor 2410 2412 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2412 : Holds checkMinor 2412 2414 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2414 : Holds checkMinor 2414 2416 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2416 : Holds checkMinor 2416 2418 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2418 : Holds checkMinor 2418 2420 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2420 : Holds checkMinor 2420 2422 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2422 : Holds checkMinor 2422 2424 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2424 : Holds checkMinor 2424 2426 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2426 : Holds checkMinor 2426 2428 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2428 : Holds checkMinor 2428 2430 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2430 : Holds checkMinor 2430 2432 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2432 : Holds checkMinor 2432 2434 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2434 : Holds checkMinor 2434 2436 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2436 : Holds checkMinor 2436 2438 :=
  Span.holds (by decide +kernel)

theorem rangeMinor2406 : Holds checkMinor 2406 2438 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor2406 sectionMinor2408) (Holds.concat sectionMinor2410 sectionMinor2412)) (Holds.concat (Holds.concat sectionMinor2414 sectionMinor2416) (Holds.concat sectionMinor2418 sectionMinor2420))) (Holds.concat (Holds.concat (Holds.concat sectionMinor2422 sectionMinor2424) (Holds.concat sectionMinor2426 sectionMinor2428)) (Holds.concat (Holds.concat sectionMinor2430 sectionMinor2432) (Holds.concat sectionMinor2434 sectionMinor2436))))

end Sic4.Anchor.Replay.Roots

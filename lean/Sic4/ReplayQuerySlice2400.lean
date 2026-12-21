import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionQuery2400 : Holds checkQuery 2400 2416 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery2416 : Holds checkQuery 2416 2432 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery2432 : Holds checkQuery 2432 2448 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery2448 : Holds checkQuery 2448 2464 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery2464 : Holds checkQuery 2464 2480 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery2480 : Holds checkQuery 2480 2496 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery2496 : Holds checkQuery 2496 2512 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery2512 : Holds checkQuery 2512 2528 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery2528 : Holds checkQuery 2528 2544 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery2544 : Holds checkQuery 2544 2560 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery2560 : Holds checkQuery 2560 2576 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery2576 : Holds checkQuery 2576 2592 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery2592 : Holds checkQuery 2592 2608 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery2608 : Holds checkQuery 2608 2624 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery2624 : Holds checkQuery 2624 2640 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery2640 : Holds checkQuery 2640 2656 :=
  Span.holds (by decide +kernel)

theorem rangeQuery2400 : Holds checkQuery 2400 2656 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionQuery2400 sectionQuery2416) (Holds.concat sectionQuery2432 sectionQuery2448)) (Holds.concat (Holds.concat sectionQuery2464 sectionQuery2480) (Holds.concat sectionQuery2496 sectionQuery2512))) (Holds.concat (Holds.concat (Holds.concat sectionQuery2528 sectionQuery2544) (Holds.concat sectionQuery2560 sectionQuery2576)) (Holds.concat (Holds.concat sectionQuery2592 sectionQuery2608) (Holds.concat sectionQuery2624 sectionQuery2640))))

end Sic4.Anchor.Replay.Roots

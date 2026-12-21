import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor2694 : Holds checkMinor 2694 2696 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2696 : Holds checkMinor 2696 2698 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2698 : Holds checkMinor 2698 2700 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2700 : Holds checkMinor 2700 2702 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2702 : Holds checkMinor 2702 2704 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2704 : Holds checkMinor 2704 2706 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2706 : Holds checkMinor 2706 2708 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2708 : Holds checkMinor 2708 2710 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2710 : Holds checkMinor 2710 2712 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2712 : Holds checkMinor 2712 2714 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2714 : Holds checkMinor 2714 2716 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2716 : Holds checkMinor 2716 2718 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2718 : Holds checkMinor 2718 2720 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2720 : Holds checkMinor 2720 2722 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2722 : Holds checkMinor 2722 2724 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2724 : Holds checkMinor 2724 2726 :=
  Span.holds (by decide +kernel)

theorem rangeMinor2694 : Holds checkMinor 2694 2726 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor2694 sectionMinor2696) (Holds.concat sectionMinor2698 sectionMinor2700)) (Holds.concat (Holds.concat sectionMinor2702 sectionMinor2704) (Holds.concat sectionMinor2706 sectionMinor2708))) (Holds.concat (Holds.concat (Holds.concat sectionMinor2710 sectionMinor2712) (Holds.concat sectionMinor2714 sectionMinor2716)) (Holds.concat (Holds.concat sectionMinor2718 sectionMinor2720) (Holds.concat sectionMinor2722 sectionMinor2724))))

end Sic4.Anchor.Replay.Roots

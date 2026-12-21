import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor6790 : Holds checkMinor 6790 6792 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6792 : Holds checkMinor 6792 6794 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6794 : Holds checkMinor 6794 6796 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6796 : Holds checkMinor 6796 6798 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6798 : Holds checkMinor 6798 6800 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6800 : Holds checkMinor 6800 6802 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6802 : Holds checkMinor 6802 6804 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6804 : Holds checkMinor 6804 6806 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6806 : Holds checkMinor 6806 6808 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6808 : Holds checkMinor 6808 6810 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6810 : Holds checkMinor 6810 6812 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6812 : Holds checkMinor 6812 6814 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6814 : Holds checkMinor 6814 6816 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6816 : Holds checkMinor 6816 6818 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6818 : Holds checkMinor 6818 6820 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6820 : Holds checkMinor 6820 6822 :=
  Span.holds (by decide +kernel)

theorem rangeMinor6790 : Holds checkMinor 6790 6822 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor6790 sectionMinor6792) (Holds.concat sectionMinor6794 sectionMinor6796)) (Holds.concat (Holds.concat sectionMinor6798 sectionMinor6800) (Holds.concat sectionMinor6802 sectionMinor6804))) (Holds.concat (Holds.concat (Holds.concat sectionMinor6806 sectionMinor6808) (Holds.concat sectionMinor6810 sectionMinor6812)) (Holds.concat (Holds.concat sectionMinor6814 sectionMinor6816) (Holds.concat sectionMinor6818 sectionMinor6820))))

end Sic4.Anchor.Replay.Roots

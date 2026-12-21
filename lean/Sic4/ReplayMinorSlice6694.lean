import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor6694 : Holds checkMinor 6694 6696 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6696 : Holds checkMinor 6696 6698 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6698 : Holds checkMinor 6698 6700 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6700 : Holds checkMinor 6700 6702 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6702 : Holds checkMinor 6702 6704 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6704 : Holds checkMinor 6704 6706 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6706 : Holds checkMinor 6706 6708 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6708 : Holds checkMinor 6708 6710 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6710 : Holds checkMinor 6710 6712 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6712 : Holds checkMinor 6712 6714 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6714 : Holds checkMinor 6714 6716 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6716 : Holds checkMinor 6716 6718 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6718 : Holds checkMinor 6718 6720 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6720 : Holds checkMinor 6720 6722 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6722 : Holds checkMinor 6722 6724 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6724 : Holds checkMinor 6724 6726 :=
  Span.holds (by decide +kernel)

theorem rangeMinor6694 : Holds checkMinor 6694 6726 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor6694 sectionMinor6696) (Holds.concat sectionMinor6698 sectionMinor6700)) (Holds.concat (Holds.concat sectionMinor6702 sectionMinor6704) (Holds.concat sectionMinor6706 sectionMinor6708))) (Holds.concat (Holds.concat (Holds.concat sectionMinor6710 sectionMinor6712) (Holds.concat sectionMinor6714 sectionMinor6716)) (Holds.concat (Holds.concat sectionMinor6718 sectionMinor6720) (Holds.concat sectionMinor6722 sectionMinor6724))))

end Sic4.Anchor.Replay.Roots

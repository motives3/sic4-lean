import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionQuery10592 : Holds checkQuery 10592 10608 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery10608 : Holds checkQuery 10608 10624 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery10624 : Holds checkQuery 10624 10640 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery10640 : Holds checkQuery 10640 10656 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery10656 : Holds checkQuery 10656 10672 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery10672 : Holds checkQuery 10672 10688 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery10688 : Holds checkQuery 10688 10704 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery10704 : Holds checkQuery 10704 10720 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery10720 : Holds checkQuery 10720 10736 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery10736 : Holds checkQuery 10736 10752 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery10752 : Holds checkQuery 10752 10768 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery10768 : Holds checkQuery 10768 10784 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery10784 : Holds checkQuery 10784 10800 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery10800 : Holds checkQuery 10800 10816 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery10816 : Holds checkQuery 10816 10832 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery10832 : Holds checkQuery 10832 10848 :=
  Span.holds (by decide +kernel)

theorem rangeQuery10592 : Holds checkQuery 10592 10848 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionQuery10592 sectionQuery10608) (Holds.concat sectionQuery10624 sectionQuery10640)) (Holds.concat (Holds.concat sectionQuery10656 sectionQuery10672) (Holds.concat sectionQuery10688 sectionQuery10704))) (Holds.concat (Holds.concat (Holds.concat sectionQuery10720 sectionQuery10736) (Holds.concat sectionQuery10752 sectionQuery10768)) (Holds.concat (Holds.concat sectionQuery10784 sectionQuery10800) (Holds.concat sectionQuery10816 sectionQuery10832))))

end Sic4.Anchor.Replay.Roots

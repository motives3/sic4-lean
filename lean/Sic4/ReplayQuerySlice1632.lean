import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionQuery1632 : Holds checkQuery 1632 1648 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery1648 : Holds checkQuery 1648 1664 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery1664 : Holds checkQuery 1664 1680 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery1680 : Holds checkQuery 1680 1696 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery1696 : Holds checkQuery 1696 1712 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery1712 : Holds checkQuery 1712 1728 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery1728 : Holds checkQuery 1728 1744 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery1744 : Holds checkQuery 1744 1760 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery1760 : Holds checkQuery 1760 1776 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery1776 : Holds checkQuery 1776 1792 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery1792 : Holds checkQuery 1792 1808 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery1808 : Holds checkQuery 1808 1824 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery1824 : Holds checkQuery 1824 1840 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery1840 : Holds checkQuery 1840 1856 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery1856 : Holds checkQuery 1856 1872 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery1872 : Holds checkQuery 1872 1888 :=
  Span.holds (by decide +kernel)

theorem rangeQuery1632 : Holds checkQuery 1632 1888 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionQuery1632 sectionQuery1648) (Holds.concat sectionQuery1664 sectionQuery1680)) (Holds.concat (Holds.concat sectionQuery1696 sectionQuery1712) (Holds.concat sectionQuery1728 sectionQuery1744))) (Holds.concat (Holds.concat (Holds.concat sectionQuery1760 sectionQuery1776) (Holds.concat sectionQuery1792 sectionQuery1808)) (Holds.concat (Holds.concat sectionQuery1824 sectionQuery1840) (Holds.concat sectionQuery1856 sectionQuery1872))))

end Sic4.Anchor.Replay.Roots

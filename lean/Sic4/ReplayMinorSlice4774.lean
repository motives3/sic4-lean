import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor4774 : Holds checkMinor 4774 4776 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4776 : Holds checkMinor 4776 4778 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4778 : Holds checkMinor 4778 4780 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4780 : Holds checkMinor 4780 4782 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4782 : Holds checkMinor 4782 4784 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4784 : Holds checkMinor 4784 4786 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4786 : Holds checkMinor 4786 4788 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4788 : Holds checkMinor 4788 4790 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4790 : Holds checkMinor 4790 4792 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4792 : Holds checkMinor 4792 4794 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4794 : Holds checkMinor 4794 4796 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4796 : Holds checkMinor 4796 4798 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4798 : Holds checkMinor 4798 4800 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4800 : Holds checkMinor 4800 4802 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4802 : Holds checkMinor 4802 4804 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4804 : Holds checkMinor 4804 4806 :=
  Span.holds (by decide +kernel)

theorem rangeMinor4774 : Holds checkMinor 4774 4806 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor4774 sectionMinor4776) (Holds.concat sectionMinor4778 sectionMinor4780)) (Holds.concat (Holds.concat sectionMinor4782 sectionMinor4784) (Holds.concat sectionMinor4786 sectionMinor4788))) (Holds.concat (Holds.concat (Holds.concat sectionMinor4790 sectionMinor4792) (Holds.concat sectionMinor4794 sectionMinor4796)) (Holds.concat (Holds.concat sectionMinor4798 sectionMinor4800) (Holds.concat sectionMinor4802 sectionMinor4804))))

end Sic4.Anchor.Replay.Roots

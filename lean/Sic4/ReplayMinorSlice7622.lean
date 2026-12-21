import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor7622 : Holds checkMinor 7622 7624 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7624 : Holds checkMinor 7624 7626 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7626 : Holds checkMinor 7626 7628 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7628 : Holds checkMinor 7628 7630 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7630 : Holds checkMinor 7630 7632 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7632 : Holds checkMinor 7632 7634 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7634 : Holds checkMinor 7634 7636 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7636 : Holds checkMinor 7636 7638 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7638 : Holds checkMinor 7638 7640 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7640 : Holds checkMinor 7640 7642 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7642 : Holds checkMinor 7642 7644 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7644 : Holds checkMinor 7644 7646 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7646 : Holds checkMinor 7646 7648 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7648 : Holds checkMinor 7648 7650 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7650 : Holds checkMinor 7650 7652 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7652 : Holds checkMinor 7652 7654 :=
  Span.holds (by decide +kernel)

theorem rangeMinor7622 : Holds checkMinor 7622 7654 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor7622 sectionMinor7624) (Holds.concat sectionMinor7626 sectionMinor7628)) (Holds.concat (Holds.concat sectionMinor7630 sectionMinor7632) (Holds.concat sectionMinor7634 sectionMinor7636))) (Holds.concat (Holds.concat (Holds.concat sectionMinor7638 sectionMinor7640) (Holds.concat sectionMinor7642 sectionMinor7644)) (Holds.concat (Holds.concat sectionMinor7646 sectionMinor7648) (Holds.concat sectionMinor7650 sectionMinor7652))))

end Sic4.Anchor.Replay.Roots

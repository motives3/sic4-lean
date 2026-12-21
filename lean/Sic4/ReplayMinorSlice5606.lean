import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor5606 : Holds checkMinor 5606 5608 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5608 : Holds checkMinor 5608 5610 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5610 : Holds checkMinor 5610 5612 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5612 : Holds checkMinor 5612 5614 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5614 : Holds checkMinor 5614 5616 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5616 : Holds checkMinor 5616 5618 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5618 : Holds checkMinor 5618 5620 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5620 : Holds checkMinor 5620 5622 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5622 : Holds checkMinor 5622 5624 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5624 : Holds checkMinor 5624 5626 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5626 : Holds checkMinor 5626 5628 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5628 : Holds checkMinor 5628 5630 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5630 : Holds checkMinor 5630 5632 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5632 : Holds checkMinor 5632 5634 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5634 : Holds checkMinor 5634 5636 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5636 : Holds checkMinor 5636 5638 :=
  Span.holds (by decide +kernel)

theorem rangeMinor5606 : Holds checkMinor 5606 5638 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor5606 sectionMinor5608) (Holds.concat sectionMinor5610 sectionMinor5612)) (Holds.concat (Holds.concat sectionMinor5614 sectionMinor5616) (Holds.concat sectionMinor5618 sectionMinor5620))) (Holds.concat (Holds.concat (Holds.concat sectionMinor5622 sectionMinor5624) (Holds.concat sectionMinor5626 sectionMinor5628)) (Holds.concat (Holds.concat sectionMinor5630 sectionMinor5632) (Holds.concat sectionMinor5634 sectionMinor5636))))

end Sic4.Anchor.Replay.Roots

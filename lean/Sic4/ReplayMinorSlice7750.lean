import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor7750 : Holds checkMinor 7750 7752 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7752 : Holds checkMinor 7752 7754 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7754 : Holds checkMinor 7754 7756 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7756 : Holds checkMinor 7756 7758 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7758 : Holds checkMinor 7758 7760 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7760 : Holds checkMinor 7760 7762 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7762 : Holds checkMinor 7762 7764 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7764 : Holds checkMinor 7764 7766 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7766 : Holds checkMinor 7766 7768 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7768 : Holds checkMinor 7768 7770 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7770 : Holds checkMinor 7770 7772 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7772 : Holds checkMinor 7772 7774 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7774 : Holds checkMinor 7774 7776 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7776 : Holds checkMinor 7776 7778 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7778 : Holds checkMinor 7778 7780 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7780 : Holds checkMinor 7780 7782 :=
  Span.holds (by decide +kernel)

theorem rangeMinor7750 : Holds checkMinor 7750 7782 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor7750 sectionMinor7752) (Holds.concat sectionMinor7754 sectionMinor7756)) (Holds.concat (Holds.concat sectionMinor7758 sectionMinor7760) (Holds.concat sectionMinor7762 sectionMinor7764))) (Holds.concat (Holds.concat (Holds.concat sectionMinor7766 sectionMinor7768) (Holds.concat sectionMinor7770 sectionMinor7772)) (Holds.concat (Holds.concat sectionMinor7774 sectionMinor7776) (Holds.concat sectionMinor7778 sectionMinor7780))))

end Sic4.Anchor.Replay.Roots

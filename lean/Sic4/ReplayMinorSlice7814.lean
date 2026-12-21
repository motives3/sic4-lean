import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor7814 : Holds checkMinor 7814 7816 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7816 : Holds checkMinor 7816 7818 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7818 : Holds checkMinor 7818 7820 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7820 : Holds checkMinor 7820 7822 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7822 : Holds checkMinor 7822 7824 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7824 : Holds checkMinor 7824 7826 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7826 : Holds checkMinor 7826 7828 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7828 : Holds checkMinor 7828 7830 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7830 : Holds checkMinor 7830 7832 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7832 : Holds checkMinor 7832 7834 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7834 : Holds checkMinor 7834 7836 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7836 : Holds checkMinor 7836 7838 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7838 : Holds checkMinor 7838 7840 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7840 : Holds checkMinor 7840 7842 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7842 : Holds checkMinor 7842 7844 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7844 : Holds checkMinor 7844 7846 :=
  Span.holds (by decide +kernel)

theorem rangeMinor7814 : Holds checkMinor 7814 7846 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor7814 sectionMinor7816) (Holds.concat sectionMinor7818 sectionMinor7820)) (Holds.concat (Holds.concat sectionMinor7822 sectionMinor7824) (Holds.concat sectionMinor7826 sectionMinor7828))) (Holds.concat (Holds.concat (Holds.concat sectionMinor7830 sectionMinor7832) (Holds.concat sectionMinor7834 sectionMinor7836)) (Holds.concat (Holds.concat sectionMinor7838 sectionMinor7840) (Holds.concat sectionMinor7842 sectionMinor7844))))

end Sic4.Anchor.Replay.Roots

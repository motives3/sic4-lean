import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor4806 : Holds checkMinor 4806 4808 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4808 : Holds checkMinor 4808 4810 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4810 : Holds checkMinor 4810 4812 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4812 : Holds checkMinor 4812 4814 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4814 : Holds checkMinor 4814 4816 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4816 : Holds checkMinor 4816 4818 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4818 : Holds checkMinor 4818 4820 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4820 : Holds checkMinor 4820 4822 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4822 : Holds checkMinor 4822 4824 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4824 : Holds checkMinor 4824 4826 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4826 : Holds checkMinor 4826 4828 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4828 : Holds checkMinor 4828 4830 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4830 : Holds checkMinor 4830 4832 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4832 : Holds checkMinor 4832 4834 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4834 : Holds checkMinor 4834 4836 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4836 : Holds checkMinor 4836 4838 :=
  Span.holds (by decide +kernel)

theorem rangeMinor4806 : Holds checkMinor 4806 4838 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor4806 sectionMinor4808) (Holds.concat sectionMinor4810 sectionMinor4812)) (Holds.concat (Holds.concat sectionMinor4814 sectionMinor4816) (Holds.concat sectionMinor4818 sectionMinor4820))) (Holds.concat (Holds.concat (Holds.concat sectionMinor4822 sectionMinor4824) (Holds.concat sectionMinor4826 sectionMinor4828)) (Holds.concat (Holds.concat sectionMinor4830 sectionMinor4832) (Holds.concat sectionMinor4834 sectionMinor4836))))

end Sic4.Anchor.Replay.Roots

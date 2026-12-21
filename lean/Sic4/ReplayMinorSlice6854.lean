import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor6854 : Holds checkMinor 6854 6856 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6856 : Holds checkMinor 6856 6858 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6858 : Holds checkMinor 6858 6860 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6860 : Holds checkMinor 6860 6862 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6862 : Holds checkMinor 6862 6864 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6864 : Holds checkMinor 6864 6866 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6866 : Holds checkMinor 6866 6868 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6868 : Holds checkMinor 6868 6870 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6870 : Holds checkMinor 6870 6872 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6872 : Holds checkMinor 6872 6874 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6874 : Holds checkMinor 6874 6876 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6876 : Holds checkMinor 6876 6878 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6878 : Holds checkMinor 6878 6880 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6880 : Holds checkMinor 6880 6882 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6882 : Holds checkMinor 6882 6884 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6884 : Holds checkMinor 6884 6886 :=
  Span.holds (by decide +kernel)

theorem rangeMinor6854 : Holds checkMinor 6854 6886 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor6854 sectionMinor6856) (Holds.concat sectionMinor6858 sectionMinor6860)) (Holds.concat (Holds.concat sectionMinor6862 sectionMinor6864) (Holds.concat sectionMinor6866 sectionMinor6868))) (Holds.concat (Holds.concat (Holds.concat sectionMinor6870 sectionMinor6872) (Holds.concat sectionMinor6874 sectionMinor6876)) (Holds.concat (Holds.concat sectionMinor6878 sectionMinor6880) (Holds.concat sectionMinor6882 sectionMinor6884))))

end Sic4.Anchor.Replay.Roots

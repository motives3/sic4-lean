import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor838 : Holds checkMinor 838 840 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor840 : Holds checkMinor 840 842 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor842 : Holds checkMinor 842 844 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor844 : Holds checkMinor 844 846 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor846 : Holds checkMinor 846 848 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor848 : Holds checkMinor 848 850 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor850 : Holds checkMinor 850 852 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor852 : Holds checkMinor 852 854 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor854 : Holds checkMinor 854 856 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor856 : Holds checkMinor 856 858 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor858 : Holds checkMinor 858 860 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor860 : Holds checkMinor 860 862 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor862 : Holds checkMinor 862 864 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor864 : Holds checkMinor 864 866 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor866 : Holds checkMinor 866 868 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor868 : Holds checkMinor 868 870 :=
  Span.holds (by decide +kernel)

theorem rangeMinor838 : Holds checkMinor 838 870 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor838 sectionMinor840) (Holds.concat sectionMinor842 sectionMinor844)) (Holds.concat (Holds.concat sectionMinor846 sectionMinor848) (Holds.concat sectionMinor850 sectionMinor852))) (Holds.concat (Holds.concat (Holds.concat sectionMinor854 sectionMinor856) (Holds.concat sectionMinor858 sectionMinor860)) (Holds.concat (Holds.concat sectionMinor862 sectionMinor864) (Holds.concat sectionMinor866 sectionMinor868))))

end Sic4.Anchor.Replay.Roots

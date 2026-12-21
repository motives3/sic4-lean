import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor1030 : Holds checkMinor 1030 1032 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1032 : Holds checkMinor 1032 1034 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1034 : Holds checkMinor 1034 1036 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1036 : Holds checkMinor 1036 1038 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1038 : Holds checkMinor 1038 1040 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1040 : Holds checkMinor 1040 1042 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1042 : Holds checkMinor 1042 1044 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1044 : Holds checkMinor 1044 1046 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1046 : Holds checkMinor 1046 1048 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1048 : Holds checkMinor 1048 1050 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1050 : Holds checkMinor 1050 1052 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1052 : Holds checkMinor 1052 1054 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1054 : Holds checkMinor 1054 1056 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1056 : Holds checkMinor 1056 1058 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1058 : Holds checkMinor 1058 1060 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1060 : Holds checkMinor 1060 1062 :=
  Span.holds (by decide +kernel)

theorem rangeMinor1030 : Holds checkMinor 1030 1062 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor1030 sectionMinor1032) (Holds.concat sectionMinor1034 sectionMinor1036)) (Holds.concat (Holds.concat sectionMinor1038 sectionMinor1040) (Holds.concat sectionMinor1042 sectionMinor1044))) (Holds.concat (Holds.concat (Holds.concat sectionMinor1046 sectionMinor1048) (Holds.concat sectionMinor1050 sectionMinor1052)) (Holds.concat (Holds.concat sectionMinor1054 sectionMinor1056) (Holds.concat sectionMinor1058 sectionMinor1060))))

end Sic4.Anchor.Replay.Roots

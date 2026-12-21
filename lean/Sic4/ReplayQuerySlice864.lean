import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionQuery864 : Holds checkQuery 864 880 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery880 : Holds checkQuery 880 896 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery896 : Holds checkQuery 896 912 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery912 : Holds checkQuery 912 928 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery928 : Holds checkQuery 928 944 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery944 : Holds checkQuery 944 960 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery960 : Holds checkQuery 960 976 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery976 : Holds checkQuery 976 992 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery992 : Holds checkQuery 992 1008 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery1008 : Holds checkQuery 1008 1024 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery1024 : Holds checkQuery 1024 1040 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery1040 : Holds checkQuery 1040 1056 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery1056 : Holds checkQuery 1056 1072 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery1072 : Holds checkQuery 1072 1088 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery1088 : Holds checkQuery 1088 1104 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery1104 : Holds checkQuery 1104 1120 :=
  Span.holds (by decide +kernel)

theorem rangeQuery864 : Holds checkQuery 864 1120 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionQuery864 sectionQuery880) (Holds.concat sectionQuery896 sectionQuery912)) (Holds.concat (Holds.concat sectionQuery928 sectionQuery944) (Holds.concat sectionQuery960 sectionQuery976))) (Holds.concat (Holds.concat (Holds.concat sectionQuery992 sectionQuery1008) (Holds.concat sectionQuery1024 sectionQuery1040)) (Holds.concat (Holds.concat sectionQuery1056 sectionQuery1072) (Holds.concat sectionQuery1088 sectionQuery1104))))

end Sic4.Anchor.Replay.Roots

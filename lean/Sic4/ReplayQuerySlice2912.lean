import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionQuery2912 : Holds checkQuery 2912 2928 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery2928 : Holds checkQuery 2928 2944 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery2944 : Holds checkQuery 2944 2960 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery2960 : Holds checkQuery 2960 2976 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery2976 : Holds checkQuery 2976 2992 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery2992 : Holds checkQuery 2992 3008 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery3008 : Holds checkQuery 3008 3024 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery3024 : Holds checkQuery 3024 3040 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery3040 : Holds checkQuery 3040 3056 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery3056 : Holds checkQuery 3056 3072 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery3072 : Holds checkQuery 3072 3088 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery3088 : Holds checkQuery 3088 3104 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery3104 : Holds checkQuery 3104 3120 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery3120 : Holds checkQuery 3120 3136 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery3136 : Holds checkQuery 3136 3152 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery3152 : Holds checkQuery 3152 3168 :=
  Span.holds (by decide +kernel)

theorem rangeQuery2912 : Holds checkQuery 2912 3168 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionQuery2912 sectionQuery2928) (Holds.concat sectionQuery2944 sectionQuery2960)) (Holds.concat (Holds.concat sectionQuery2976 sectionQuery2992) (Holds.concat sectionQuery3008 sectionQuery3024))) (Holds.concat (Holds.concat (Holds.concat sectionQuery3040 sectionQuery3056) (Holds.concat sectionQuery3072 sectionQuery3088)) (Holds.concat (Holds.concat sectionQuery3104 sectionQuery3120) (Holds.concat sectionQuery3136 sectionQuery3152))))

end Sic4.Anchor.Replay.Roots

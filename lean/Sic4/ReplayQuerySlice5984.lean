import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionQuery5984 : Holds checkQuery 5984 6000 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery6000 : Holds checkQuery 6000 6016 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery6016 : Holds checkQuery 6016 6032 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery6032 : Holds checkQuery 6032 6048 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery6048 : Holds checkQuery 6048 6064 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery6064 : Holds checkQuery 6064 6080 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery6080 : Holds checkQuery 6080 6096 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery6096 : Holds checkQuery 6096 6112 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery6112 : Holds checkQuery 6112 6128 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery6128 : Holds checkQuery 6128 6144 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery6144 : Holds checkQuery 6144 6160 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery6160 : Holds checkQuery 6160 6176 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery6176 : Holds checkQuery 6176 6192 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery6192 : Holds checkQuery 6192 6208 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery6208 : Holds checkQuery 6208 6224 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery6224 : Holds checkQuery 6224 6240 :=
  Span.holds (by decide +kernel)

theorem rangeQuery5984 : Holds checkQuery 5984 6240 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionQuery5984 sectionQuery6000) (Holds.concat sectionQuery6016 sectionQuery6032)) (Holds.concat (Holds.concat sectionQuery6048 sectionQuery6064) (Holds.concat sectionQuery6080 sectionQuery6096))) (Holds.concat (Holds.concat (Holds.concat sectionQuery6112 sectionQuery6128) (Holds.concat sectionQuery6144 sectionQuery6160)) (Holds.concat (Holds.concat sectionQuery6176 sectionQuery6192) (Holds.concat sectionQuery6208 sectionQuery6224))))

end Sic4.Anchor.Replay.Roots

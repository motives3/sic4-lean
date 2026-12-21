import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionQuery5728 : Holds checkQuery 5728 5744 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery5744 : Holds checkQuery 5744 5760 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery5760 : Holds checkQuery 5760 5776 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery5776 : Holds checkQuery 5776 5792 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery5792 : Holds checkQuery 5792 5808 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery5808 : Holds checkQuery 5808 5824 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery5824 : Holds checkQuery 5824 5840 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery5840 : Holds checkQuery 5840 5856 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery5856 : Holds checkQuery 5856 5872 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery5872 : Holds checkQuery 5872 5888 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery5888 : Holds checkQuery 5888 5904 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery5904 : Holds checkQuery 5904 5920 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery5920 : Holds checkQuery 5920 5936 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery5936 : Holds checkQuery 5936 5952 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery5952 : Holds checkQuery 5952 5968 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery5968 : Holds checkQuery 5968 5984 :=
  Span.holds (by decide +kernel)

theorem rangeQuery5728 : Holds checkQuery 5728 5984 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionQuery5728 sectionQuery5744) (Holds.concat sectionQuery5760 sectionQuery5776)) (Holds.concat (Holds.concat sectionQuery5792 sectionQuery5808) (Holds.concat sectionQuery5824 sectionQuery5840))) (Holds.concat (Holds.concat (Holds.concat sectionQuery5856 sectionQuery5872) (Holds.concat sectionQuery5888 sectionQuery5904)) (Holds.concat (Holds.concat sectionQuery5920 sectionQuery5936) (Holds.concat sectionQuery5952 sectionQuery5968))))

end Sic4.Anchor.Replay.Roots

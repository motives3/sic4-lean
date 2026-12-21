import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionQuery4704 : Holds checkQuery 4704 4720 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery4720 : Holds checkQuery 4720 4736 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery4736 : Holds checkQuery 4736 4752 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery4752 : Holds checkQuery 4752 4768 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery4768 : Holds checkQuery 4768 4784 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery4784 : Holds checkQuery 4784 4800 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery4800 : Holds checkQuery 4800 4816 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery4816 : Holds checkQuery 4816 4832 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery4832 : Holds checkQuery 4832 4848 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery4848 : Holds checkQuery 4848 4864 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery4864 : Holds checkQuery 4864 4880 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery4880 : Holds checkQuery 4880 4896 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery4896 : Holds checkQuery 4896 4912 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery4912 : Holds checkQuery 4912 4928 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery4928 : Holds checkQuery 4928 4944 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery4944 : Holds checkQuery 4944 4960 :=
  Span.holds (by decide +kernel)

theorem rangeQuery4704 : Holds checkQuery 4704 4960 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionQuery4704 sectionQuery4720) (Holds.concat sectionQuery4736 sectionQuery4752)) (Holds.concat (Holds.concat sectionQuery4768 sectionQuery4784) (Holds.concat sectionQuery4800 sectionQuery4816))) (Holds.concat (Holds.concat (Holds.concat sectionQuery4832 sectionQuery4848) (Holds.concat sectionQuery4864 sectionQuery4880)) (Holds.concat (Holds.concat sectionQuery4896 sectionQuery4912) (Holds.concat sectionQuery4928 sectionQuery4944))))

end Sic4.Anchor.Replay.Roots

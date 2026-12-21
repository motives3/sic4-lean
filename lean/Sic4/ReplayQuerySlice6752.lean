import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionQuery6752 : Holds checkQuery 6752 6768 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery6768 : Holds checkQuery 6768 6784 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery6784 : Holds checkQuery 6784 6800 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery6800 : Holds checkQuery 6800 6816 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery6816 : Holds checkQuery 6816 6832 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery6832 : Holds checkQuery 6832 6848 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery6848 : Holds checkQuery 6848 6864 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery6864 : Holds checkQuery 6864 6880 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery6880 : Holds checkQuery 6880 6896 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery6896 : Holds checkQuery 6896 6912 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery6912 : Holds checkQuery 6912 6928 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery6928 : Holds checkQuery 6928 6944 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery6944 : Holds checkQuery 6944 6960 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery6960 : Holds checkQuery 6960 6976 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery6976 : Holds checkQuery 6976 6992 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery6992 : Holds checkQuery 6992 7008 :=
  Span.holds (by decide +kernel)

theorem rangeQuery6752 : Holds checkQuery 6752 7008 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionQuery6752 sectionQuery6768) (Holds.concat sectionQuery6784 sectionQuery6800)) (Holds.concat (Holds.concat sectionQuery6816 sectionQuery6832) (Holds.concat sectionQuery6848 sectionQuery6864))) (Holds.concat (Holds.concat (Holds.concat sectionQuery6880 sectionQuery6896) (Holds.concat sectionQuery6912 sectionQuery6928)) (Holds.concat (Holds.concat sectionQuery6944 sectionQuery6960) (Holds.concat sectionQuery6976 sectionQuery6992))))

end Sic4.Anchor.Replay.Roots

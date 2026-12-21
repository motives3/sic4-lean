import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor966 : Holds checkMinor 966 968 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor968 : Holds checkMinor 968 970 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor970 : Holds checkMinor 970 972 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor972 : Holds checkMinor 972 974 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor974 : Holds checkMinor 974 976 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor976 : Holds checkMinor 976 978 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor978 : Holds checkMinor 978 980 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor980 : Holds checkMinor 980 982 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor982 : Holds checkMinor 982 984 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor984 : Holds checkMinor 984 986 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor986 : Holds checkMinor 986 988 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor988 : Holds checkMinor 988 990 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor990 : Holds checkMinor 990 992 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor992 : Holds checkMinor 992 994 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor994 : Holds checkMinor 994 996 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor996 : Holds checkMinor 996 998 :=
  Span.holds (by decide +kernel)

theorem rangeMinor966 : Holds checkMinor 966 998 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor966 sectionMinor968) (Holds.concat sectionMinor970 sectionMinor972)) (Holds.concat (Holds.concat sectionMinor974 sectionMinor976) (Holds.concat sectionMinor978 sectionMinor980))) (Holds.concat (Holds.concat (Holds.concat sectionMinor982 sectionMinor984) (Holds.concat sectionMinor986 sectionMinor988)) (Holds.concat (Holds.concat sectionMinor990 sectionMinor992) (Holds.concat sectionMinor994 sectionMinor996))))

end Sic4.Anchor.Replay.Roots

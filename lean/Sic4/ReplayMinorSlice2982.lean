import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor2982 : Holds checkMinor 2982 2984 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2984 : Holds checkMinor 2984 2986 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2986 : Holds checkMinor 2986 2988 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2988 : Holds checkMinor 2988 2990 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2990 : Holds checkMinor 2990 2992 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2992 : Holds checkMinor 2992 2994 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2994 : Holds checkMinor 2994 2996 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2996 : Holds checkMinor 2996 2998 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2998 : Holds checkMinor 2998 3000 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3000 : Holds checkMinor 3000 3002 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3002 : Holds checkMinor 3002 3004 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3004 : Holds checkMinor 3004 3006 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3006 : Holds checkMinor 3006 3008 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3008 : Holds checkMinor 3008 3010 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3010 : Holds checkMinor 3010 3012 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3012 : Holds checkMinor 3012 3014 :=
  Span.holds (by decide +kernel)

theorem rangeMinor2982 : Holds checkMinor 2982 3014 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor2982 sectionMinor2984) (Holds.concat sectionMinor2986 sectionMinor2988)) (Holds.concat (Holds.concat sectionMinor2990 sectionMinor2992) (Holds.concat sectionMinor2994 sectionMinor2996))) (Holds.concat (Holds.concat (Holds.concat sectionMinor2998 sectionMinor3000) (Holds.concat sectionMinor3002 sectionMinor3004)) (Holds.concat (Holds.concat sectionMinor3006 sectionMinor3008) (Holds.concat sectionMinor3010 sectionMinor3012))))

end Sic4.Anchor.Replay.Roots

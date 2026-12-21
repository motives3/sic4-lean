import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor5990 : Holds checkMinor 5990 5992 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5992 : Holds checkMinor 5992 5994 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5994 : Holds checkMinor 5994 5996 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5996 : Holds checkMinor 5996 5998 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5998 : Holds checkMinor 5998 6000 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6000 : Holds checkMinor 6000 6002 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6002 : Holds checkMinor 6002 6004 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6004 : Holds checkMinor 6004 6006 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6006 : Holds checkMinor 6006 6008 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6008 : Holds checkMinor 6008 6010 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6010 : Holds checkMinor 6010 6012 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6012 : Holds checkMinor 6012 6014 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6014 : Holds checkMinor 6014 6016 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6016 : Holds checkMinor 6016 6018 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6018 : Holds checkMinor 6018 6020 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6020 : Holds checkMinor 6020 6022 :=
  Span.holds (by decide +kernel)

theorem rangeMinor5990 : Holds checkMinor 5990 6022 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor5990 sectionMinor5992) (Holds.concat sectionMinor5994 sectionMinor5996)) (Holds.concat (Holds.concat sectionMinor5998 sectionMinor6000) (Holds.concat sectionMinor6002 sectionMinor6004))) (Holds.concat (Holds.concat (Holds.concat sectionMinor6006 sectionMinor6008) (Holds.concat sectionMinor6010 sectionMinor6012)) (Holds.concat (Holds.concat sectionMinor6014 sectionMinor6016) (Holds.concat sectionMinor6018 sectionMinor6020))))

end Sic4.Anchor.Replay.Roots

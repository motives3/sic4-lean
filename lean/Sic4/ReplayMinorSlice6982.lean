import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor6982 : Holds checkMinor 6982 6984 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6984 : Holds checkMinor 6984 6986 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6986 : Holds checkMinor 6986 6988 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6988 : Holds checkMinor 6988 6990 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6990 : Holds checkMinor 6990 6992 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6992 : Holds checkMinor 6992 6994 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6994 : Holds checkMinor 6994 6996 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6996 : Holds checkMinor 6996 6998 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6998 : Holds checkMinor 6998 7000 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7000 : Holds checkMinor 7000 7002 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7002 : Holds checkMinor 7002 7004 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7004 : Holds checkMinor 7004 7006 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7006 : Holds checkMinor 7006 7008 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7008 : Holds checkMinor 7008 7010 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7010 : Holds checkMinor 7010 7012 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7012 : Holds checkMinor 7012 7014 :=
  Span.holds (by decide +kernel)

theorem rangeMinor6982 : Holds checkMinor 6982 7014 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor6982 sectionMinor6984) (Holds.concat sectionMinor6986 sectionMinor6988)) (Holds.concat (Holds.concat sectionMinor6990 sectionMinor6992) (Holds.concat sectionMinor6994 sectionMinor6996))) (Holds.concat (Holds.concat (Holds.concat sectionMinor6998 sectionMinor7000) (Holds.concat sectionMinor7002 sectionMinor7004)) (Holds.concat (Holds.concat sectionMinor7006 sectionMinor7008) (Holds.concat sectionMinor7010 sectionMinor7012))))

end Sic4.Anchor.Replay.Roots

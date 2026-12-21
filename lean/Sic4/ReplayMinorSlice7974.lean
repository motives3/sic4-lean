import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor7974 : Holds checkMinor 7974 7976 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7976 : Holds checkMinor 7976 7978 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7978 : Holds checkMinor 7978 7980 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7980 : Holds checkMinor 7980 7982 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7982 : Holds checkMinor 7982 7984 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7984 : Holds checkMinor 7984 7986 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7986 : Holds checkMinor 7986 7988 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7988 : Holds checkMinor 7988 7990 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7990 : Holds checkMinor 7990 7992 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7992 : Holds checkMinor 7992 7994 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7994 : Holds checkMinor 7994 7996 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7996 : Holds checkMinor 7996 7998 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7998 : Holds checkMinor 7998 8000 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor8000 : Holds checkMinor 8000 8002 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor8002 : Holds checkMinor 8002 8004 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor8004 : Holds checkMinor 8004 8006 :=
  Span.holds (by decide +kernel)

theorem rangeMinor7974 : Holds checkMinor 7974 8006 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor7974 sectionMinor7976) (Holds.concat sectionMinor7978 sectionMinor7980)) (Holds.concat (Holds.concat sectionMinor7982 sectionMinor7984) (Holds.concat sectionMinor7986 sectionMinor7988))) (Holds.concat (Holds.concat (Holds.concat sectionMinor7990 sectionMinor7992) (Holds.concat sectionMinor7994 sectionMinor7996)) (Holds.concat (Holds.concat sectionMinor7998 sectionMinor8000) (Holds.concat sectionMinor8002 sectionMinor8004))))

end Sic4.Anchor.Replay.Roots

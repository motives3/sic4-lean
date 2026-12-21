import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor3974 : Holds checkMinor 3974 3976 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3976 : Holds checkMinor 3976 3978 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3978 : Holds checkMinor 3978 3980 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3980 : Holds checkMinor 3980 3982 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3982 : Holds checkMinor 3982 3984 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3984 : Holds checkMinor 3984 3986 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3986 : Holds checkMinor 3986 3988 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3988 : Holds checkMinor 3988 3990 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3990 : Holds checkMinor 3990 3992 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3992 : Holds checkMinor 3992 3994 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3994 : Holds checkMinor 3994 3996 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3996 : Holds checkMinor 3996 3998 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3998 : Holds checkMinor 3998 4000 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4000 : Holds checkMinor 4000 4002 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4002 : Holds checkMinor 4002 4004 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4004 : Holds checkMinor 4004 4006 :=
  Span.holds (by decide +kernel)

theorem rangeMinor3974 : Holds checkMinor 3974 4006 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor3974 sectionMinor3976) (Holds.concat sectionMinor3978 sectionMinor3980)) (Holds.concat (Holds.concat sectionMinor3982 sectionMinor3984) (Holds.concat sectionMinor3986 sectionMinor3988))) (Holds.concat (Holds.concat (Holds.concat sectionMinor3990 sectionMinor3992) (Holds.concat sectionMinor3994 sectionMinor3996)) (Holds.concat (Holds.concat sectionMinor3998 sectionMinor4000) (Holds.concat sectionMinor4002 sectionMinor4004))))

end Sic4.Anchor.Replay.Roots

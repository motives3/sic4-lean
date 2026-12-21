import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor4966 : Holds checkMinor 4966 4968 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4968 : Holds checkMinor 4968 4970 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4970 : Holds checkMinor 4970 4972 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4972 : Holds checkMinor 4972 4974 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4974 : Holds checkMinor 4974 4976 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4976 : Holds checkMinor 4976 4978 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4978 : Holds checkMinor 4978 4980 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4980 : Holds checkMinor 4980 4982 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4982 : Holds checkMinor 4982 4984 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4984 : Holds checkMinor 4984 4986 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4986 : Holds checkMinor 4986 4988 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4988 : Holds checkMinor 4988 4990 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4990 : Holds checkMinor 4990 4992 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4992 : Holds checkMinor 4992 4994 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4994 : Holds checkMinor 4994 4996 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4996 : Holds checkMinor 4996 4998 :=
  Span.holds (by decide +kernel)

theorem rangeMinor4966 : Holds checkMinor 4966 4998 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor4966 sectionMinor4968) (Holds.concat sectionMinor4970 sectionMinor4972)) (Holds.concat (Holds.concat sectionMinor4974 sectionMinor4976) (Holds.concat sectionMinor4978 sectionMinor4980))) (Holds.concat (Holds.concat (Holds.concat sectionMinor4982 sectionMinor4984) (Holds.concat sectionMinor4986 sectionMinor4988)) (Holds.concat (Holds.concat sectionMinor4990 sectionMinor4992) (Holds.concat sectionMinor4994 sectionMinor4996))))

end Sic4.Anchor.Replay.Roots

import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor6950 : Holds checkMinor 6950 6952 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6952 : Holds checkMinor 6952 6954 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6954 : Holds checkMinor 6954 6956 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6956 : Holds checkMinor 6956 6958 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6958 : Holds checkMinor 6958 6960 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6960 : Holds checkMinor 6960 6962 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6962 : Holds checkMinor 6962 6964 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6964 : Holds checkMinor 6964 6966 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6966 : Holds checkMinor 6966 6968 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6968 : Holds checkMinor 6968 6970 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6970 : Holds checkMinor 6970 6972 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6972 : Holds checkMinor 6972 6974 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6974 : Holds checkMinor 6974 6976 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6976 : Holds checkMinor 6976 6978 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6978 : Holds checkMinor 6978 6980 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6980 : Holds checkMinor 6980 6982 :=
  Span.holds (by decide +kernel)

theorem rangeMinor6950 : Holds checkMinor 6950 6982 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor6950 sectionMinor6952) (Holds.concat sectionMinor6954 sectionMinor6956)) (Holds.concat (Holds.concat sectionMinor6958 sectionMinor6960) (Holds.concat sectionMinor6962 sectionMinor6964))) (Holds.concat (Holds.concat (Holds.concat sectionMinor6966 sectionMinor6968) (Holds.concat sectionMinor6970 sectionMinor6972)) (Holds.concat (Holds.concat sectionMinor6974 sectionMinor6976) (Holds.concat sectionMinor6978 sectionMinor6980))))

end Sic4.Anchor.Replay.Roots

import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor5958 : Holds checkMinor 5958 5960 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5960 : Holds checkMinor 5960 5962 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5962 : Holds checkMinor 5962 5964 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5964 : Holds checkMinor 5964 5966 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5966 : Holds checkMinor 5966 5968 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5968 : Holds checkMinor 5968 5970 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5970 : Holds checkMinor 5970 5972 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5972 : Holds checkMinor 5972 5974 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5974 : Holds checkMinor 5974 5976 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5976 : Holds checkMinor 5976 5978 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5978 : Holds checkMinor 5978 5980 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5980 : Holds checkMinor 5980 5982 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5982 : Holds checkMinor 5982 5984 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5984 : Holds checkMinor 5984 5986 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5986 : Holds checkMinor 5986 5988 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5988 : Holds checkMinor 5988 5990 :=
  Span.holds (by decide +kernel)

theorem rangeMinor5958 : Holds checkMinor 5958 5990 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor5958 sectionMinor5960) (Holds.concat sectionMinor5962 sectionMinor5964)) (Holds.concat (Holds.concat sectionMinor5966 sectionMinor5968) (Holds.concat sectionMinor5970 sectionMinor5972))) (Holds.concat (Holds.concat (Holds.concat sectionMinor5974 sectionMinor5976) (Holds.concat sectionMinor5978 sectionMinor5980)) (Holds.concat (Holds.concat sectionMinor5982 sectionMinor5984) (Holds.concat sectionMinor5986 sectionMinor5988))))

end Sic4.Anchor.Replay.Roots

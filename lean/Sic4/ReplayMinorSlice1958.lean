import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor1958 : Holds checkMinor 1958 1960 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1960 : Holds checkMinor 1960 1962 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1962 : Holds checkMinor 1962 1964 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1964 : Holds checkMinor 1964 1966 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1966 : Holds checkMinor 1966 1968 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1968 : Holds checkMinor 1968 1970 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1970 : Holds checkMinor 1970 1972 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1972 : Holds checkMinor 1972 1974 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1974 : Holds checkMinor 1974 1976 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1976 : Holds checkMinor 1976 1978 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1978 : Holds checkMinor 1978 1980 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1980 : Holds checkMinor 1980 1982 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1982 : Holds checkMinor 1982 1984 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1984 : Holds checkMinor 1984 1986 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1986 : Holds checkMinor 1986 1988 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1988 : Holds checkMinor 1988 1990 :=
  Span.holds (by decide +kernel)

theorem rangeMinor1958 : Holds checkMinor 1958 1990 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor1958 sectionMinor1960) (Holds.concat sectionMinor1962 sectionMinor1964)) (Holds.concat (Holds.concat sectionMinor1966 sectionMinor1968) (Holds.concat sectionMinor1970 sectionMinor1972))) (Holds.concat (Holds.concat (Holds.concat sectionMinor1974 sectionMinor1976) (Holds.concat sectionMinor1978 sectionMinor1980)) (Holds.concat (Holds.concat sectionMinor1982 sectionMinor1984) (Holds.concat sectionMinor1986 sectionMinor1988))))

end Sic4.Anchor.Replay.Roots

import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor7942 : Holds checkMinor 7942 7944 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7944 : Holds checkMinor 7944 7946 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7946 : Holds checkMinor 7946 7948 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7948 : Holds checkMinor 7948 7950 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7950 : Holds checkMinor 7950 7952 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7952 : Holds checkMinor 7952 7954 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7954 : Holds checkMinor 7954 7956 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7956 : Holds checkMinor 7956 7958 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7958 : Holds checkMinor 7958 7960 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7960 : Holds checkMinor 7960 7962 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7962 : Holds checkMinor 7962 7964 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7964 : Holds checkMinor 7964 7966 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7966 : Holds checkMinor 7966 7968 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7968 : Holds checkMinor 7968 7970 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7970 : Holds checkMinor 7970 7972 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7972 : Holds checkMinor 7972 7974 :=
  Span.holds (by decide +kernel)

theorem rangeMinor7942 : Holds checkMinor 7942 7974 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor7942 sectionMinor7944) (Holds.concat sectionMinor7946 sectionMinor7948)) (Holds.concat (Holds.concat sectionMinor7950 sectionMinor7952) (Holds.concat sectionMinor7954 sectionMinor7956))) (Holds.concat (Holds.concat (Holds.concat sectionMinor7958 sectionMinor7960) (Holds.concat sectionMinor7962 sectionMinor7964)) (Holds.concat (Holds.concat sectionMinor7966 sectionMinor7968) (Holds.concat sectionMinor7970 sectionMinor7972))))

end Sic4.Anchor.Replay.Roots

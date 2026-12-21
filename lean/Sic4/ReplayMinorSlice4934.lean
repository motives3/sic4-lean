import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor4934 : Holds checkMinor 4934 4936 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4936 : Holds checkMinor 4936 4938 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4938 : Holds checkMinor 4938 4940 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4940 : Holds checkMinor 4940 4942 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4942 : Holds checkMinor 4942 4944 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4944 : Holds checkMinor 4944 4946 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4946 : Holds checkMinor 4946 4948 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4948 : Holds checkMinor 4948 4950 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4950 : Holds checkMinor 4950 4952 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4952 : Holds checkMinor 4952 4954 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4954 : Holds checkMinor 4954 4956 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4956 : Holds checkMinor 4956 4958 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4958 : Holds checkMinor 4958 4960 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4960 : Holds checkMinor 4960 4962 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4962 : Holds checkMinor 4962 4964 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor4964 : Holds checkMinor 4964 4966 :=
  Span.holds (by decide +kernel)

theorem rangeMinor4934 : Holds checkMinor 4934 4966 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor4934 sectionMinor4936) (Holds.concat sectionMinor4938 sectionMinor4940)) (Holds.concat (Holds.concat sectionMinor4942 sectionMinor4944) (Holds.concat sectionMinor4946 sectionMinor4948))) (Holds.concat (Holds.concat (Holds.concat sectionMinor4950 sectionMinor4952) (Holds.concat sectionMinor4954 sectionMinor4956)) (Holds.concat (Holds.concat sectionMinor4958 sectionMinor4960) (Holds.concat sectionMinor4962 sectionMinor4964))))

end Sic4.Anchor.Replay.Roots

import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor5926 : Holds checkMinor 5926 5928 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5928 : Holds checkMinor 5928 5930 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5930 : Holds checkMinor 5930 5932 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5932 : Holds checkMinor 5932 5934 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5934 : Holds checkMinor 5934 5936 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5936 : Holds checkMinor 5936 5938 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5938 : Holds checkMinor 5938 5940 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5940 : Holds checkMinor 5940 5942 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5942 : Holds checkMinor 5942 5944 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5944 : Holds checkMinor 5944 5946 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5946 : Holds checkMinor 5946 5948 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5948 : Holds checkMinor 5948 5950 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5950 : Holds checkMinor 5950 5952 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5952 : Holds checkMinor 5952 5954 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5954 : Holds checkMinor 5954 5956 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5956 : Holds checkMinor 5956 5958 :=
  Span.holds (by decide +kernel)

theorem rangeMinor5926 : Holds checkMinor 5926 5958 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor5926 sectionMinor5928) (Holds.concat sectionMinor5930 sectionMinor5932)) (Holds.concat (Holds.concat sectionMinor5934 sectionMinor5936) (Holds.concat sectionMinor5938 sectionMinor5940))) (Holds.concat (Holds.concat (Holds.concat sectionMinor5942 sectionMinor5944) (Holds.concat sectionMinor5946 sectionMinor5948)) (Holds.concat (Holds.concat sectionMinor5950 sectionMinor5952) (Holds.concat sectionMinor5954 sectionMinor5956))))

end Sic4.Anchor.Replay.Roots

import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor934 : Holds checkMinor 934 936 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor936 : Holds checkMinor 936 938 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor938 : Holds checkMinor 938 940 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor940 : Holds checkMinor 940 942 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor942 : Holds checkMinor 942 944 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor944 : Holds checkMinor 944 946 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor946 : Holds checkMinor 946 948 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor948 : Holds checkMinor 948 950 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor950 : Holds checkMinor 950 952 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor952 : Holds checkMinor 952 954 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor954 : Holds checkMinor 954 956 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor956 : Holds checkMinor 956 958 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor958 : Holds checkMinor 958 960 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor960 : Holds checkMinor 960 962 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor962 : Holds checkMinor 962 964 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor964 : Holds checkMinor 964 966 :=
  Span.holds (by decide +kernel)

theorem rangeMinor934 : Holds checkMinor 934 966 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor934 sectionMinor936) (Holds.concat sectionMinor938 sectionMinor940)) (Holds.concat (Holds.concat sectionMinor942 sectionMinor944) (Holds.concat sectionMinor946 sectionMinor948))) (Holds.concat (Holds.concat (Holds.concat sectionMinor950 sectionMinor952) (Holds.concat sectionMinor954 sectionMinor956)) (Holds.concat (Holds.concat sectionMinor958 sectionMinor960) (Holds.concat sectionMinor962 sectionMinor964))))

end Sic4.Anchor.Replay.Roots

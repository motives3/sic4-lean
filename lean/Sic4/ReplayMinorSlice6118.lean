import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor6118 : Holds checkMinor 6118 6120 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6120 : Holds checkMinor 6120 6122 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6122 : Holds checkMinor 6122 6124 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6124 : Holds checkMinor 6124 6126 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6126 : Holds checkMinor 6126 6128 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6128 : Holds checkMinor 6128 6130 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6130 : Holds checkMinor 6130 6132 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6132 : Holds checkMinor 6132 6134 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6134 : Holds checkMinor 6134 6136 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6136 : Holds checkMinor 6136 6138 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6138 : Holds checkMinor 6138 6140 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6140 : Holds checkMinor 6140 6142 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6142 : Holds checkMinor 6142 6144 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6144 : Holds checkMinor 6144 6146 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6146 : Holds checkMinor 6146 6148 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6148 : Holds checkMinor 6148 6150 :=
  Span.holds (by decide +kernel)

theorem rangeMinor6118 : Holds checkMinor 6118 6150 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor6118 sectionMinor6120) (Holds.concat sectionMinor6122 sectionMinor6124)) (Holds.concat (Holds.concat sectionMinor6126 sectionMinor6128) (Holds.concat sectionMinor6130 sectionMinor6132))) (Holds.concat (Holds.concat (Holds.concat sectionMinor6134 sectionMinor6136) (Holds.concat sectionMinor6138 sectionMinor6140)) (Holds.concat (Holds.concat sectionMinor6142 sectionMinor6144) (Holds.concat sectionMinor6146 sectionMinor6148))))

end Sic4.Anchor.Replay.Roots

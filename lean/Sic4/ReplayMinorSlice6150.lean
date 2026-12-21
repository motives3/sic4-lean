import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor6150 : Holds checkMinor 6150 6152 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6152 : Holds checkMinor 6152 6154 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6154 : Holds checkMinor 6154 6156 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6156 : Holds checkMinor 6156 6158 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6158 : Holds checkMinor 6158 6160 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6160 : Holds checkMinor 6160 6162 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6162 : Holds checkMinor 6162 6164 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6164 : Holds checkMinor 6164 6166 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6166 : Holds checkMinor 6166 6168 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6168 : Holds checkMinor 6168 6170 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6170 : Holds checkMinor 6170 6172 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6172 : Holds checkMinor 6172 6174 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6174 : Holds checkMinor 6174 6176 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6176 : Holds checkMinor 6176 6178 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6178 : Holds checkMinor 6178 6180 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6180 : Holds checkMinor 6180 6182 :=
  Span.holds (by decide +kernel)

theorem rangeMinor6150 : Holds checkMinor 6150 6182 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor6150 sectionMinor6152) (Holds.concat sectionMinor6154 sectionMinor6156)) (Holds.concat (Holds.concat sectionMinor6158 sectionMinor6160) (Holds.concat sectionMinor6162 sectionMinor6164))) (Holds.concat (Holds.concat (Holds.concat sectionMinor6166 sectionMinor6168) (Holds.concat sectionMinor6170 sectionMinor6172)) (Holds.concat (Holds.concat sectionMinor6174 sectionMinor6176) (Holds.concat sectionMinor6178 sectionMinor6180))))

end Sic4.Anchor.Replay.Roots

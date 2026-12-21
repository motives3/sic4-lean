import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor3142 : Holds checkMinor 3142 3144 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3144 : Holds checkMinor 3144 3146 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3146 : Holds checkMinor 3146 3148 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3148 : Holds checkMinor 3148 3150 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3150 : Holds checkMinor 3150 3152 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3152 : Holds checkMinor 3152 3154 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3154 : Holds checkMinor 3154 3156 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3156 : Holds checkMinor 3156 3158 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3158 : Holds checkMinor 3158 3160 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3160 : Holds checkMinor 3160 3162 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3162 : Holds checkMinor 3162 3164 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3164 : Holds checkMinor 3164 3166 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3166 : Holds checkMinor 3166 3168 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3168 : Holds checkMinor 3168 3170 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3170 : Holds checkMinor 3170 3172 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3172 : Holds checkMinor 3172 3174 :=
  Span.holds (by decide +kernel)

theorem rangeMinor3142 : Holds checkMinor 3142 3174 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor3142 sectionMinor3144) (Holds.concat sectionMinor3146 sectionMinor3148)) (Holds.concat (Holds.concat sectionMinor3150 sectionMinor3152) (Holds.concat sectionMinor3154 sectionMinor3156))) (Holds.concat (Holds.concat (Holds.concat sectionMinor3158 sectionMinor3160) (Holds.concat sectionMinor3162 sectionMinor3164)) (Holds.concat (Holds.concat sectionMinor3166 sectionMinor3168) (Holds.concat sectionMinor3170 sectionMinor3172))))

end Sic4.Anchor.Replay.Roots

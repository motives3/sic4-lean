import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor7142 : Holds checkMinor 7142 7144 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7144 : Holds checkMinor 7144 7146 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7146 : Holds checkMinor 7146 7148 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7148 : Holds checkMinor 7148 7150 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7150 : Holds checkMinor 7150 7152 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7152 : Holds checkMinor 7152 7154 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7154 : Holds checkMinor 7154 7156 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7156 : Holds checkMinor 7156 7158 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7158 : Holds checkMinor 7158 7160 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7160 : Holds checkMinor 7160 7162 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7162 : Holds checkMinor 7162 7164 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7164 : Holds checkMinor 7164 7166 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7166 : Holds checkMinor 7166 7168 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7168 : Holds checkMinor 7168 7170 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7170 : Holds checkMinor 7170 7172 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7172 : Holds checkMinor 7172 7174 :=
  Span.holds (by decide +kernel)

theorem rangeMinor7142 : Holds checkMinor 7142 7174 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor7142 sectionMinor7144) (Holds.concat sectionMinor7146 sectionMinor7148)) (Holds.concat (Holds.concat sectionMinor7150 sectionMinor7152) (Holds.concat sectionMinor7154 sectionMinor7156))) (Holds.concat (Holds.concat (Holds.concat sectionMinor7158 sectionMinor7160) (Holds.concat sectionMinor7162 sectionMinor7164)) (Holds.concat (Holds.concat sectionMinor7166 sectionMinor7168) (Holds.concat sectionMinor7170 sectionMinor7172))))

end Sic4.Anchor.Replay.Roots

import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor7910 : Holds checkMinor 7910 7912 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7912 : Holds checkMinor 7912 7914 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7914 : Holds checkMinor 7914 7916 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7916 : Holds checkMinor 7916 7918 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7918 : Holds checkMinor 7918 7920 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7920 : Holds checkMinor 7920 7922 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7922 : Holds checkMinor 7922 7924 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7924 : Holds checkMinor 7924 7926 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7926 : Holds checkMinor 7926 7928 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7928 : Holds checkMinor 7928 7930 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7930 : Holds checkMinor 7930 7932 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7932 : Holds checkMinor 7932 7934 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7934 : Holds checkMinor 7934 7936 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7936 : Holds checkMinor 7936 7938 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7938 : Holds checkMinor 7938 7940 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7940 : Holds checkMinor 7940 7942 :=
  Span.holds (by decide +kernel)

theorem rangeMinor7910 : Holds checkMinor 7910 7942 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor7910 sectionMinor7912) (Holds.concat sectionMinor7914 sectionMinor7916)) (Holds.concat (Holds.concat sectionMinor7918 sectionMinor7920) (Holds.concat sectionMinor7922 sectionMinor7924))) (Holds.concat (Holds.concat (Holds.concat sectionMinor7926 sectionMinor7928) (Holds.concat sectionMinor7930 sectionMinor7932)) (Holds.concat (Holds.concat sectionMinor7934 sectionMinor7936) (Holds.concat sectionMinor7938 sectionMinor7940))))

end Sic4.Anchor.Replay.Roots

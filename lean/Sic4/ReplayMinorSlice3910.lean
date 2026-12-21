import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor3910 : Holds checkMinor 3910 3912 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3912 : Holds checkMinor 3912 3914 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3914 : Holds checkMinor 3914 3916 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3916 : Holds checkMinor 3916 3918 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3918 : Holds checkMinor 3918 3920 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3920 : Holds checkMinor 3920 3922 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3922 : Holds checkMinor 3922 3924 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3924 : Holds checkMinor 3924 3926 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3926 : Holds checkMinor 3926 3928 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3928 : Holds checkMinor 3928 3930 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3930 : Holds checkMinor 3930 3932 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3932 : Holds checkMinor 3932 3934 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3934 : Holds checkMinor 3934 3936 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3936 : Holds checkMinor 3936 3938 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3938 : Holds checkMinor 3938 3940 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor3940 : Holds checkMinor 3940 3942 :=
  Span.holds (by decide +kernel)

theorem rangeMinor3910 : Holds checkMinor 3910 3942 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor3910 sectionMinor3912) (Holds.concat sectionMinor3914 sectionMinor3916)) (Holds.concat (Holds.concat sectionMinor3918 sectionMinor3920) (Holds.concat sectionMinor3922 sectionMinor3924))) (Holds.concat (Holds.concat (Holds.concat sectionMinor3926 sectionMinor3928) (Holds.concat sectionMinor3930 sectionMinor3932)) (Holds.concat (Holds.concat sectionMinor3934 sectionMinor3936) (Holds.concat sectionMinor3938 sectionMinor3940))))

end Sic4.Anchor.Replay.Roots

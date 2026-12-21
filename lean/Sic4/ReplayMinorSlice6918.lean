import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor6918 : Holds checkMinor 6918 6920 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6920 : Holds checkMinor 6920 6922 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6922 : Holds checkMinor 6922 6924 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6924 : Holds checkMinor 6924 6926 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6926 : Holds checkMinor 6926 6928 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6928 : Holds checkMinor 6928 6930 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6930 : Holds checkMinor 6930 6932 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6932 : Holds checkMinor 6932 6934 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6934 : Holds checkMinor 6934 6936 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6936 : Holds checkMinor 6936 6938 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6938 : Holds checkMinor 6938 6940 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6940 : Holds checkMinor 6940 6942 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6942 : Holds checkMinor 6942 6944 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6944 : Holds checkMinor 6944 6946 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6946 : Holds checkMinor 6946 6948 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6948 : Holds checkMinor 6948 6950 :=
  Span.holds (by decide +kernel)

theorem rangeMinor6918 : Holds checkMinor 6918 6950 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor6918 sectionMinor6920) (Holds.concat sectionMinor6922 sectionMinor6924)) (Holds.concat (Holds.concat sectionMinor6926 sectionMinor6928) (Holds.concat sectionMinor6930 sectionMinor6932))) (Holds.concat (Holds.concat (Holds.concat sectionMinor6934 sectionMinor6936) (Holds.concat sectionMinor6938 sectionMinor6940)) (Holds.concat (Holds.concat sectionMinor6942 sectionMinor6944) (Holds.concat sectionMinor6946 sectionMinor6948))))

end Sic4.Anchor.Replay.Roots

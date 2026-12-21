import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor902 : Holds checkMinor 902 904 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor904 : Holds checkMinor 904 906 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor906 : Holds checkMinor 906 908 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor908 : Holds checkMinor 908 910 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor910 : Holds checkMinor 910 912 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor912 : Holds checkMinor 912 914 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor914 : Holds checkMinor 914 916 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor916 : Holds checkMinor 916 918 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor918 : Holds checkMinor 918 920 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor920 : Holds checkMinor 920 922 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor922 : Holds checkMinor 922 924 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor924 : Holds checkMinor 924 926 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor926 : Holds checkMinor 926 928 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor928 : Holds checkMinor 928 930 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor930 : Holds checkMinor 930 932 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor932 : Holds checkMinor 932 934 :=
  Span.holds (by decide +kernel)

theorem rangeMinor902 : Holds checkMinor 902 934 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor902 sectionMinor904) (Holds.concat sectionMinor906 sectionMinor908)) (Holds.concat (Holds.concat sectionMinor910 sectionMinor912) (Holds.concat sectionMinor914 sectionMinor916))) (Holds.concat (Holds.concat (Holds.concat sectionMinor918 sectionMinor920) (Holds.concat sectionMinor922 sectionMinor924)) (Holds.concat (Holds.concat sectionMinor926 sectionMinor928) (Holds.concat sectionMinor930 sectionMinor932))))

end Sic4.Anchor.Replay.Roots

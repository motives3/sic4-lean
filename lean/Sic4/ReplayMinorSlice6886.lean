import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor6886 : Holds checkMinor 6886 6888 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6888 : Holds checkMinor 6888 6890 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6890 : Holds checkMinor 6890 6892 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6892 : Holds checkMinor 6892 6894 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6894 : Holds checkMinor 6894 6896 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6896 : Holds checkMinor 6896 6898 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6898 : Holds checkMinor 6898 6900 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6900 : Holds checkMinor 6900 6902 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6902 : Holds checkMinor 6902 6904 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6904 : Holds checkMinor 6904 6906 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6906 : Holds checkMinor 6906 6908 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6908 : Holds checkMinor 6908 6910 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6910 : Holds checkMinor 6910 6912 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6912 : Holds checkMinor 6912 6914 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6914 : Holds checkMinor 6914 6916 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6916 : Holds checkMinor 6916 6918 :=
  Span.holds (by decide +kernel)

theorem rangeMinor6886 : Holds checkMinor 6886 6918 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor6886 sectionMinor6888) (Holds.concat sectionMinor6890 sectionMinor6892)) (Holds.concat (Holds.concat sectionMinor6894 sectionMinor6896) (Holds.concat sectionMinor6898 sectionMinor6900))) (Holds.concat (Holds.concat (Holds.concat sectionMinor6902 sectionMinor6904) (Holds.concat sectionMinor6906 sectionMinor6908)) (Holds.concat (Holds.concat sectionMinor6910 sectionMinor6912) (Holds.concat sectionMinor6914 sectionMinor6916))))

end Sic4.Anchor.Replay.Roots

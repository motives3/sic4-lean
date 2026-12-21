import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor5414 : Holds checkMinor 5414 5416 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5416 : Holds checkMinor 5416 5418 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5418 : Holds checkMinor 5418 5420 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5420 : Holds checkMinor 5420 5422 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5422 : Holds checkMinor 5422 5424 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5424 : Holds checkMinor 5424 5426 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5426 : Holds checkMinor 5426 5428 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5428 : Holds checkMinor 5428 5430 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5430 : Holds checkMinor 5430 5432 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5432 : Holds checkMinor 5432 5434 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5434 : Holds checkMinor 5434 5436 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5436 : Holds checkMinor 5436 5438 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5438 : Holds checkMinor 5438 5440 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5440 : Holds checkMinor 5440 5442 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5442 : Holds checkMinor 5442 5444 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5444 : Holds checkMinor 5444 5446 :=
  Span.holds (by decide +kernel)

theorem rangeMinor5414 : Holds checkMinor 5414 5446 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor5414 sectionMinor5416) (Holds.concat sectionMinor5418 sectionMinor5420)) (Holds.concat (Holds.concat sectionMinor5422 sectionMinor5424) (Holds.concat sectionMinor5426 sectionMinor5428))) (Holds.concat (Holds.concat (Holds.concat sectionMinor5430 sectionMinor5432) (Holds.concat sectionMinor5434 sectionMinor5436)) (Holds.concat (Holds.concat sectionMinor5438 sectionMinor5440) (Holds.concat sectionMinor5442 sectionMinor5444))))

end Sic4.Anchor.Replay.Roots

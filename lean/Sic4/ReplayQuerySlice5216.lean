import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionQuery5216 : Holds checkQuery 5216 5232 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery5232 : Holds checkQuery 5232 5248 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery5248 : Holds checkQuery 5248 5264 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery5264 : Holds checkQuery 5264 5280 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery5280 : Holds checkQuery 5280 5296 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery5296 : Holds checkQuery 5296 5312 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery5312 : Holds checkQuery 5312 5328 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery5328 : Holds checkQuery 5328 5344 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery5344 : Holds checkQuery 5344 5360 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery5360 : Holds checkQuery 5360 5376 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery5376 : Holds checkQuery 5376 5392 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery5392 : Holds checkQuery 5392 5408 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery5408 : Holds checkQuery 5408 5424 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery5424 : Holds checkQuery 5424 5440 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery5440 : Holds checkQuery 5440 5456 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery5456 : Holds checkQuery 5456 5472 :=
  Span.holds (by decide +kernel)

theorem rangeQuery5216 : Holds checkQuery 5216 5472 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionQuery5216 sectionQuery5232) (Holds.concat sectionQuery5248 sectionQuery5264)) (Holds.concat (Holds.concat sectionQuery5280 sectionQuery5296) (Holds.concat sectionQuery5312 sectionQuery5328))) (Holds.concat (Holds.concat (Holds.concat sectionQuery5344 sectionQuery5360) (Holds.concat sectionQuery5376 sectionQuery5392)) (Holds.concat (Holds.concat sectionQuery5408 sectionQuery5424) (Holds.concat sectionQuery5440 sectionQuery5456))))

end Sic4.Anchor.Replay.Roots

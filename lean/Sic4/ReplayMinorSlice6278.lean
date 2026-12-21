import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor6278 : Holds checkMinor 6278 6280 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6280 : Holds checkMinor 6280 6282 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6282 : Holds checkMinor 6282 6284 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6284 : Holds checkMinor 6284 6286 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6286 : Holds checkMinor 6286 6288 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6288 : Holds checkMinor 6288 6290 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6290 : Holds checkMinor 6290 6292 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6292 : Holds checkMinor 6292 6294 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6294 : Holds checkMinor 6294 6296 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6296 : Holds checkMinor 6296 6298 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6298 : Holds checkMinor 6298 6300 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6300 : Holds checkMinor 6300 6302 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6302 : Holds checkMinor 6302 6304 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6304 : Holds checkMinor 6304 6306 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6306 : Holds checkMinor 6306 6308 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor6308 : Holds checkMinor 6308 6310 :=
  Span.holds (by decide +kernel)

theorem rangeMinor6278 : Holds checkMinor 6278 6310 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor6278 sectionMinor6280) (Holds.concat sectionMinor6282 sectionMinor6284)) (Holds.concat (Holds.concat sectionMinor6286 sectionMinor6288) (Holds.concat sectionMinor6290 sectionMinor6292))) (Holds.concat (Holds.concat (Holds.concat sectionMinor6294 sectionMinor6296) (Holds.concat sectionMinor6298 sectionMinor6300)) (Holds.concat (Holds.concat sectionMinor6302 sectionMinor6304) (Holds.concat sectionMinor6306 sectionMinor6308))))

end Sic4.Anchor.Replay.Roots

import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionQuery8032 : Holds checkQuery 8032 8048 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery8048 : Holds checkQuery 8048 8064 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery8064 : Holds checkQuery 8064 8080 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery8080 : Holds checkQuery 8080 8096 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery8096 : Holds checkQuery 8096 8112 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery8112 : Holds checkQuery 8112 8128 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery8128 : Holds checkQuery 8128 8144 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery8144 : Holds checkQuery 8144 8160 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery8160 : Holds checkQuery 8160 8176 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery8176 : Holds checkQuery 8176 8192 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery8192 : Holds checkQuery 8192 8208 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery8208 : Holds checkQuery 8208 8224 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery8224 : Holds checkQuery 8224 8240 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery8240 : Holds checkQuery 8240 8256 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery8256 : Holds checkQuery 8256 8272 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery8272 : Holds checkQuery 8272 8288 :=
  Span.holds (by decide +kernel)

theorem rangeQuery8032 : Holds checkQuery 8032 8288 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionQuery8032 sectionQuery8048) (Holds.concat sectionQuery8064 sectionQuery8080)) (Holds.concat (Holds.concat sectionQuery8096 sectionQuery8112) (Holds.concat sectionQuery8128 sectionQuery8144))) (Holds.concat (Holds.concat (Holds.concat sectionQuery8160 sectionQuery8176) (Holds.concat sectionQuery8192 sectionQuery8208)) (Holds.concat (Holds.concat sectionQuery8224 sectionQuery8240) (Holds.concat sectionQuery8256 sectionQuery8272))))

end Sic4.Anchor.Replay.Roots

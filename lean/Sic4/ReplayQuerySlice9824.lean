import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionQuery9824 : Holds checkQuery 9824 9840 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery9840 : Holds checkQuery 9840 9856 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery9856 : Holds checkQuery 9856 9872 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery9872 : Holds checkQuery 9872 9888 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery9888 : Holds checkQuery 9888 9904 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery9904 : Holds checkQuery 9904 9920 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery9920 : Holds checkQuery 9920 9936 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery9936 : Holds checkQuery 9936 9952 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery9952 : Holds checkQuery 9952 9968 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery9968 : Holds checkQuery 9968 9984 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery9984 : Holds checkQuery 9984 10000 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery10000 : Holds checkQuery 10000 10016 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery10016 : Holds checkQuery 10016 10032 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery10032 : Holds checkQuery 10032 10048 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery10048 : Holds checkQuery 10048 10064 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery10064 : Holds checkQuery 10064 10080 :=
  Span.holds (by decide +kernel)

theorem rangeQuery9824 : Holds checkQuery 9824 10080 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionQuery9824 sectionQuery9840) (Holds.concat sectionQuery9856 sectionQuery9872)) (Holds.concat (Holds.concat sectionQuery9888 sectionQuery9904) (Holds.concat sectionQuery9920 sectionQuery9936))) (Holds.concat (Holds.concat (Holds.concat sectionQuery9952 sectionQuery9968) (Holds.concat sectionQuery9984 sectionQuery10000)) (Holds.concat (Holds.concat sectionQuery10016 sectionQuery10032) (Holds.concat sectionQuery10048 sectionQuery10064))))

end Sic4.Anchor.Replay.Roots

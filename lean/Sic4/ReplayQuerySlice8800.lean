import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionQuery8800 : Holds checkQuery 8800 8816 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery8816 : Holds checkQuery 8816 8832 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery8832 : Holds checkQuery 8832 8848 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery8848 : Holds checkQuery 8848 8864 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery8864 : Holds checkQuery 8864 8880 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery8880 : Holds checkQuery 8880 8896 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery8896 : Holds checkQuery 8896 8912 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery8912 : Holds checkQuery 8912 8928 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery8928 : Holds checkQuery 8928 8944 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery8944 : Holds checkQuery 8944 8960 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery8960 : Holds checkQuery 8960 8976 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery8976 : Holds checkQuery 8976 8992 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery8992 : Holds checkQuery 8992 9008 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery9008 : Holds checkQuery 9008 9024 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery9024 : Holds checkQuery 9024 9040 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery9040 : Holds checkQuery 9040 9056 :=
  Span.holds (by decide +kernel)

theorem rangeQuery8800 : Holds checkQuery 8800 9056 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionQuery8800 sectionQuery8816) (Holds.concat sectionQuery8832 sectionQuery8848)) (Holds.concat (Holds.concat sectionQuery8864 sectionQuery8880) (Holds.concat sectionQuery8896 sectionQuery8912))) (Holds.concat (Holds.concat (Holds.concat sectionQuery8928 sectionQuery8944) (Holds.concat sectionQuery8960 sectionQuery8976)) (Holds.concat (Holds.concat sectionQuery8992 sectionQuery9008) (Holds.concat sectionQuery9024 sectionQuery9040))))

end Sic4.Anchor.Replay.Roots

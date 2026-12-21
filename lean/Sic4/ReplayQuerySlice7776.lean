import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionQuery7776 : Holds checkQuery 7776 7792 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery7792 : Holds checkQuery 7792 7808 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery7808 : Holds checkQuery 7808 7824 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery7824 : Holds checkQuery 7824 7840 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery7840 : Holds checkQuery 7840 7856 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery7856 : Holds checkQuery 7856 7872 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery7872 : Holds checkQuery 7872 7888 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery7888 : Holds checkQuery 7888 7904 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery7904 : Holds checkQuery 7904 7920 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery7920 : Holds checkQuery 7920 7936 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery7936 : Holds checkQuery 7936 7952 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery7952 : Holds checkQuery 7952 7968 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery7968 : Holds checkQuery 7968 7984 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery7984 : Holds checkQuery 7984 8000 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery8000 : Holds checkQuery 8000 8016 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery8016 : Holds checkQuery 8016 8032 :=
  Span.holds (by decide +kernel)

theorem rangeQuery7776 : Holds checkQuery 7776 8032 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionQuery7776 sectionQuery7792) (Holds.concat sectionQuery7808 sectionQuery7824)) (Holds.concat (Holds.concat sectionQuery7840 sectionQuery7856) (Holds.concat sectionQuery7872 sectionQuery7888))) (Holds.concat (Holds.concat (Holds.concat sectionQuery7904 sectionQuery7920) (Holds.concat sectionQuery7936 sectionQuery7952)) (Holds.concat (Holds.concat sectionQuery7968 sectionQuery7984) (Holds.concat sectionQuery8000 sectionQuery8016))))

end Sic4.Anchor.Replay.Roots

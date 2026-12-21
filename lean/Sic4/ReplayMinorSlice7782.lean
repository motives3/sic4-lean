import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor7782 : Holds checkMinor 7782 7784 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7784 : Holds checkMinor 7784 7786 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7786 : Holds checkMinor 7786 7788 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7788 : Holds checkMinor 7788 7790 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7790 : Holds checkMinor 7790 7792 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7792 : Holds checkMinor 7792 7794 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7794 : Holds checkMinor 7794 7796 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7796 : Holds checkMinor 7796 7798 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7798 : Holds checkMinor 7798 7800 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7800 : Holds checkMinor 7800 7802 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7802 : Holds checkMinor 7802 7804 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7804 : Holds checkMinor 7804 7806 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7806 : Holds checkMinor 7806 7808 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7808 : Holds checkMinor 7808 7810 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7810 : Holds checkMinor 7810 7812 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor7812 : Holds checkMinor 7812 7814 :=
  Span.holds (by decide +kernel)

theorem rangeMinor7782 : Holds checkMinor 7782 7814 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor7782 sectionMinor7784) (Holds.concat sectionMinor7786 sectionMinor7788)) (Holds.concat (Holds.concat sectionMinor7790 sectionMinor7792) (Holds.concat sectionMinor7794 sectionMinor7796))) (Holds.concat (Holds.concat (Holds.concat sectionMinor7798 sectionMinor7800) (Holds.concat sectionMinor7802 sectionMinor7804)) (Holds.concat (Holds.concat sectionMinor7806 sectionMinor7808) (Holds.concat sectionMinor7810 sectionMinor7812))))

end Sic4.Anchor.Replay.Roots

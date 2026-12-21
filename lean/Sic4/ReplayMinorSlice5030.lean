import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor5030 : Holds checkMinor 5030 5032 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5032 : Holds checkMinor 5032 5034 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5034 : Holds checkMinor 5034 5036 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5036 : Holds checkMinor 5036 5038 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5038 : Holds checkMinor 5038 5040 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5040 : Holds checkMinor 5040 5042 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5042 : Holds checkMinor 5042 5044 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5044 : Holds checkMinor 5044 5046 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5046 : Holds checkMinor 5046 5048 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5048 : Holds checkMinor 5048 5050 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5050 : Holds checkMinor 5050 5052 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5052 : Holds checkMinor 5052 5054 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5054 : Holds checkMinor 5054 5056 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5056 : Holds checkMinor 5056 5058 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5058 : Holds checkMinor 5058 5060 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor5060 : Holds checkMinor 5060 5062 :=
  Span.holds (by decide +kernel)

theorem rangeMinor5030 : Holds checkMinor 5030 5062 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor5030 sectionMinor5032) (Holds.concat sectionMinor5034 sectionMinor5036)) (Holds.concat (Holds.concat sectionMinor5038 sectionMinor5040) (Holds.concat sectionMinor5042 sectionMinor5044))) (Holds.concat (Holds.concat (Holds.concat sectionMinor5046 sectionMinor5048) (Holds.concat sectionMinor5050 sectionMinor5052)) (Holds.concat (Holds.concat sectionMinor5054 sectionMinor5056) (Holds.concat sectionMinor5058 sectionMinor5060))))

end Sic4.Anchor.Replay.Roots

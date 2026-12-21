import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor8006 : Holds checkMinor 8006 8008 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor8008 : Holds checkMinor 8008 8010 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor8010 : Holds checkMinor 8010 8012 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor8012 : Holds checkMinor 8012 8014 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor8014 : Holds checkMinor 8014 8016 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor8016 : Holds checkMinor 8016 8018 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor8018 : Holds checkMinor 8018 8020 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor8020 : Holds checkMinor 8020 8022 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor8022 : Holds checkMinor 8022 8024 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor8024 : Holds checkMinor 8024 8026 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor8026 : Holds checkMinor 8026 8028 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor8028 : Holds checkMinor 8028 8030 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor8030 : Holds checkMinor 8030 8032 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor8032 : Holds checkMinor 8032 8034 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor8034 : Holds checkMinor 8034 8036 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor8036 : Holds checkMinor 8036 8038 :=
  Span.holds (by decide +kernel)

theorem rangeMinor8006 : Holds checkMinor 8006 8038 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor8006 sectionMinor8008) (Holds.concat sectionMinor8010 sectionMinor8012)) (Holds.concat (Holds.concat sectionMinor8014 sectionMinor8016) (Holds.concat sectionMinor8018 sectionMinor8020))) (Holds.concat (Holds.concat (Holds.concat sectionMinor8022 sectionMinor8024) (Holds.concat sectionMinor8026 sectionMinor8028)) (Holds.concat (Holds.concat sectionMinor8030 sectionMinor8032) (Holds.concat sectionMinor8034 sectionMinor8036))))

end Sic4.Anchor.Replay.Roots

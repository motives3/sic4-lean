import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor230 : Holds checkMinor 230 232 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor232 : Holds checkMinor 232 234 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor234 : Holds checkMinor 234 236 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor236 : Holds checkMinor 236 238 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor238 : Holds checkMinor 238 240 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor240 : Holds checkMinor 240 242 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor242 : Holds checkMinor 242 244 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor244 : Holds checkMinor 244 246 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor246 : Holds checkMinor 246 248 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor248 : Holds checkMinor 248 250 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor250 : Holds checkMinor 250 252 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor252 : Holds checkMinor 252 254 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor254 : Holds checkMinor 254 256 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor256 : Holds checkMinor 256 258 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor258 : Holds checkMinor 258 260 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor260 : Holds checkMinor 260 262 :=
  Span.holds (by decide +kernel)

theorem rangeMinor230 : Holds checkMinor 230 262 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor230 sectionMinor232) (Holds.concat sectionMinor234 sectionMinor236)) (Holds.concat (Holds.concat sectionMinor238 sectionMinor240) (Holds.concat sectionMinor242 sectionMinor244))) (Holds.concat (Holds.concat (Holds.concat sectionMinor246 sectionMinor248) (Holds.concat sectionMinor250 sectionMinor252)) (Holds.concat (Holds.concat sectionMinor254 sectionMinor256) (Holds.concat sectionMinor258 sectionMinor260))))

end Sic4.Anchor.Replay.Roots

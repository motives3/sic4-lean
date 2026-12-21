import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionQuery2656 : Holds checkQuery 2656 2672 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery2672 : Holds checkQuery 2672 2688 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery2688 : Holds checkQuery 2688 2704 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery2704 : Holds checkQuery 2704 2720 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery2720 : Holds checkQuery 2720 2736 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery2736 : Holds checkQuery 2736 2752 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery2752 : Holds checkQuery 2752 2768 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery2768 : Holds checkQuery 2768 2784 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery2784 : Holds checkQuery 2784 2800 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery2800 : Holds checkQuery 2800 2816 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery2816 : Holds checkQuery 2816 2832 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery2832 : Holds checkQuery 2832 2848 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery2848 : Holds checkQuery 2848 2864 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery2864 : Holds checkQuery 2864 2880 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery2880 : Holds checkQuery 2880 2896 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery2896 : Holds checkQuery 2896 2912 :=
  Span.holds (by decide +kernel)

theorem rangeQuery2656 : Holds checkQuery 2656 2912 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionQuery2656 sectionQuery2672) (Holds.concat sectionQuery2688 sectionQuery2704)) (Holds.concat (Holds.concat sectionQuery2720 sectionQuery2736) (Holds.concat sectionQuery2752 sectionQuery2768))) (Holds.concat (Holds.concat (Holds.concat sectionQuery2784 sectionQuery2800) (Holds.concat sectionQuery2816 sectionQuery2832)) (Holds.concat (Holds.concat sectionQuery2848 sectionQuery2864) (Holds.concat sectionQuery2880 sectionQuery2896))))

end Sic4.Anchor.Replay.Roots

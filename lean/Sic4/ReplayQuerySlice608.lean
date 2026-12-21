import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionQuery608 : Holds checkQuery 608 624 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery624 : Holds checkQuery 624 640 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery640 : Holds checkQuery 640 656 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery656 : Holds checkQuery 656 672 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery672 : Holds checkQuery 672 688 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery688 : Holds checkQuery 688 704 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery704 : Holds checkQuery 704 720 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery720 : Holds checkQuery 720 736 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery736 : Holds checkQuery 736 752 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery752 : Holds checkQuery 752 768 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery768 : Holds checkQuery 768 784 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery784 : Holds checkQuery 784 800 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery800 : Holds checkQuery 800 816 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery816 : Holds checkQuery 816 832 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery832 : Holds checkQuery 832 848 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery848 : Holds checkQuery 848 864 :=
  Span.holds (by decide +kernel)

theorem rangeQuery608 : Holds checkQuery 608 864 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionQuery608 sectionQuery624) (Holds.concat sectionQuery640 sectionQuery656)) (Holds.concat (Holds.concat sectionQuery672 sectionQuery688) (Holds.concat sectionQuery704 sectionQuery720))) (Holds.concat (Holds.concat (Holds.concat sectionQuery736 sectionQuery752) (Holds.concat sectionQuery768 sectionQuery784)) (Holds.concat (Holds.concat sectionQuery800 sectionQuery816) (Holds.concat sectionQuery832 sectionQuery848))))

end Sic4.Anchor.Replay.Roots

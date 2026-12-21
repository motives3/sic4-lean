import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionQuery1888 : Holds checkQuery 1888 1904 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery1904 : Holds checkQuery 1904 1920 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery1920 : Holds checkQuery 1920 1936 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery1936 : Holds checkQuery 1936 1952 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery1952 : Holds checkQuery 1952 1968 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery1968 : Holds checkQuery 1968 1984 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery1984 : Holds checkQuery 1984 2000 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery2000 : Holds checkQuery 2000 2016 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery2016 : Holds checkQuery 2016 2032 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery2032 : Holds checkQuery 2032 2048 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery2048 : Holds checkQuery 2048 2064 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery2064 : Holds checkQuery 2064 2080 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery2080 : Holds checkQuery 2080 2096 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery2096 : Holds checkQuery 2096 2112 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery2112 : Holds checkQuery 2112 2128 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery2128 : Holds checkQuery 2128 2144 :=
  Span.holds (by decide +kernel)

theorem rangeQuery1888 : Holds checkQuery 1888 2144 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionQuery1888 sectionQuery1904) (Holds.concat sectionQuery1920 sectionQuery1936)) (Holds.concat (Holds.concat sectionQuery1952 sectionQuery1968) (Holds.concat sectionQuery1984 sectionQuery2000))) (Holds.concat (Holds.concat (Holds.concat sectionQuery2016 sectionQuery2032) (Holds.concat sectionQuery2048 sectionQuery2064)) (Holds.concat (Holds.concat sectionQuery2080 sectionQuery2096) (Holds.concat sectionQuery2112 sectionQuery2128))))

end Sic4.Anchor.Replay.Roots

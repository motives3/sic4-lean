import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor1926 : Holds checkMinor 1926 1928 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1928 : Holds checkMinor 1928 1930 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1930 : Holds checkMinor 1930 1932 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1932 : Holds checkMinor 1932 1934 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1934 : Holds checkMinor 1934 1936 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1936 : Holds checkMinor 1936 1938 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1938 : Holds checkMinor 1938 1940 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1940 : Holds checkMinor 1940 1942 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1942 : Holds checkMinor 1942 1944 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1944 : Holds checkMinor 1944 1946 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1946 : Holds checkMinor 1946 1948 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1948 : Holds checkMinor 1948 1950 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1950 : Holds checkMinor 1950 1952 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1952 : Holds checkMinor 1952 1954 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1954 : Holds checkMinor 1954 1956 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1956 : Holds checkMinor 1956 1958 :=
  Span.holds (by decide +kernel)

theorem rangeMinor1926 : Holds checkMinor 1926 1958 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor1926 sectionMinor1928) (Holds.concat sectionMinor1930 sectionMinor1932)) (Holds.concat (Holds.concat sectionMinor1934 sectionMinor1936) (Holds.concat sectionMinor1938 sectionMinor1940))) (Holds.concat (Holds.concat (Holds.concat sectionMinor1942 sectionMinor1944) (Holds.concat sectionMinor1946 sectionMinor1948)) (Holds.concat (Holds.concat sectionMinor1950 sectionMinor1952) (Holds.concat sectionMinor1954 sectionMinor1956))))

end Sic4.Anchor.Replay.Roots

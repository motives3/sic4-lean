import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionMinor1990 : Holds checkMinor 1990 1992 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1992 : Holds checkMinor 1992 1994 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1994 : Holds checkMinor 1994 1996 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1996 : Holds checkMinor 1996 1998 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor1998 : Holds checkMinor 1998 2000 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2000 : Holds checkMinor 2000 2002 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2002 : Holds checkMinor 2002 2004 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2004 : Holds checkMinor 2004 2006 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2006 : Holds checkMinor 2006 2008 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2008 : Holds checkMinor 2008 2010 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2010 : Holds checkMinor 2010 2012 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2012 : Holds checkMinor 2012 2014 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2014 : Holds checkMinor 2014 2016 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2016 : Holds checkMinor 2016 2018 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2018 : Holds checkMinor 2018 2020 :=
  Span.holds (by decide +kernel)

private theorem sectionMinor2020 : Holds checkMinor 2020 2022 :=
  Span.holds (by decide +kernel)

theorem rangeMinor1990 : Holds checkMinor 1990 2022 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionMinor1990 sectionMinor1992) (Holds.concat sectionMinor1994 sectionMinor1996)) (Holds.concat (Holds.concat sectionMinor1998 sectionMinor2000) (Holds.concat sectionMinor2002 sectionMinor2004))) (Holds.concat (Holds.concat (Holds.concat sectionMinor2006 sectionMinor2008) (Holds.concat sectionMinor2010 sectionMinor2012)) (Holds.concat (Holds.concat sectionMinor2014 sectionMinor2016) (Holds.concat sectionMinor2018 sectionMinor2020))))

end Sic4.Anchor.Replay.Roots

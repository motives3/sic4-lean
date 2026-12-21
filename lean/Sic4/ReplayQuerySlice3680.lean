import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionQuery3680 : Holds checkQuery 3680 3696 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery3696 : Holds checkQuery 3696 3712 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery3712 : Holds checkQuery 3712 3728 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery3728 : Holds checkQuery 3728 3744 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery3744 : Holds checkQuery 3744 3760 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery3760 : Holds checkQuery 3760 3776 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery3776 : Holds checkQuery 3776 3792 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery3792 : Holds checkQuery 3792 3808 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery3808 : Holds checkQuery 3808 3824 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery3824 : Holds checkQuery 3824 3840 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery3840 : Holds checkQuery 3840 3856 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery3856 : Holds checkQuery 3856 3872 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery3872 : Holds checkQuery 3872 3888 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery3888 : Holds checkQuery 3888 3904 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery3904 : Holds checkQuery 3904 3920 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery3920 : Holds checkQuery 3920 3936 :=
  Span.holds (by decide +kernel)

theorem rangeQuery3680 : Holds checkQuery 3680 3936 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionQuery3680 sectionQuery3696) (Holds.concat sectionQuery3712 sectionQuery3728)) (Holds.concat (Holds.concat sectionQuery3744 sectionQuery3760) (Holds.concat sectionQuery3776 sectionQuery3792))) (Holds.concat (Holds.concat (Holds.concat sectionQuery3808 sectionQuery3824) (Holds.concat sectionQuery3840 sectionQuery3856)) (Holds.concat (Holds.concat sectionQuery3872 sectionQuery3888) (Holds.concat sectionQuery3904 sectionQuery3920))))

end Sic4.Anchor.Replay.Roots

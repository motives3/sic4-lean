import Sic4.ReplayFastRoots

namespace Sic4.Anchor.Replay.Roots
open Linear
set_option Elab.async false
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

private theorem sectionQuery5472 : Holds checkQuery 5472 5488 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery5488 : Holds checkQuery 5488 5504 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery5504 : Holds checkQuery 5504 5520 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery5520 : Holds checkQuery 5520 5536 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery5536 : Holds checkQuery 5536 5552 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery5552 : Holds checkQuery 5552 5568 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery5568 : Holds checkQuery 5568 5584 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery5584 : Holds checkQuery 5584 5600 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery5600 : Holds checkQuery 5600 5616 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery5616 : Holds checkQuery 5616 5632 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery5632 : Holds checkQuery 5632 5648 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery5648 : Holds checkQuery 5648 5664 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery5664 : Holds checkQuery 5664 5680 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery5680 : Holds checkQuery 5680 5696 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery5696 : Holds checkQuery 5696 5712 :=
  Span.holds (by decide +kernel)

private theorem sectionQuery5712 : Holds checkQuery 5712 5728 :=
  Span.holds (by decide +kernel)

theorem rangeQuery5472 : Holds checkQuery 5472 5728 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat sectionQuery5472 sectionQuery5488) (Holds.concat sectionQuery5504 sectionQuery5520)) (Holds.concat (Holds.concat sectionQuery5536 sectionQuery5552) (Holds.concat sectionQuery5568 sectionQuery5584))) (Holds.concat (Holds.concat (Holds.concat sectionQuery5600 sectionQuery5616) (Holds.concat sectionQuery5632 sectionQuery5648)) (Holds.concat (Holds.concat sectionQuery5664 sectionQuery5680) (Holds.concat sectionQuery5696 sectionQuery5712))))

end Sic4.Anchor.Replay.Roots

import Sic4.ReplayLinearSpan
import Sic4.ReplayLinearPeak

/-! Independent kernel checks of consecutive ranges of exact integer identities. -/
namespace Sic4.Anchor.Replay.Linear

set_option Elab.async false
set_option maxHeartbeats 150000000
set_option maxRecDepth 32768

private theorem cert0 : Span test 11596 11597 := by decide +kernel
private theorem cert1 : Span test 11597 11598 := by decide +kernel
private theorem cert2 : Span test 11598 11600 := by decide +kernel
private theorem cert3 : Span test 11600 11601 := by decide +kernel
private theorem cert4 : Span test 11601 11603 := by decide +kernel
private theorem cert5 : Span test 11603 11607 := by decide +kernel
private theorem cert6 : Span test 11607 11608 := by decide +kernel
private theorem cert7 : Span test 11608 11610 := by decide +kernel
private theorem cert8 : Span test 11610 11614 := by decide +kernel
private theorem cert9 : Span test 11614 11616 := by decide +kernel
private theorem cert10 : Span test 11616 11617 := by decide +kernel
private theorem cert11 : Span test 11617 11623 := by decide +kernel
private theorem cert12 : Span test 11623 11624 := by decide +kernel
private theorem cert13 : Span test 11624 11625 := by decide +kernel
private theorem cert14 : Span test 11625 11626 := by decide +kernel
private theorem cert15 : Span test 11626 11629 := by decide +kernel
private theorem cert16 : Span test 11629 11630 := by decide +kernel
private theorem cert17 : Span test 11630 11631 := by decide +kernel
private theorem cert18 : Span test 11631 11632 := by decide +kernel
private theorem cert19 : Span test 11632 11633 := by decide +kernel
private theorem cert20 : Span test 11633 11634 := by decide +kernel
private theorem cert21 : Span test 11634 11635 := by decide +kernel
private theorem cert22 : Span test 11635 11636 := by decide +kernel
private theorem cert23 : Span test 11636 11639 := by decide +kernel
private theorem cert24 : Span test 11639 11640 := by decide +kernel
private theorem cert25 : Span test 11640 11641 := by decide +kernel
private theorem cert26 : Span test 11641 11642 := by decide +kernel
private theorem cert27 : Span test 11642 11648 := by decide +kernel
private theorem cert28 : Span test 11648 11649 := by decide +kernel
private theorem cert29 : Span test 11649 11651 := by decide +kernel
private theorem cert30 : Span test 11651 11652 := by decide +kernel
private theorem cert31 : Span test 11652 11653 := by decide +kernel
private theorem cert32 : Span test 11653 11655 := by decide +kernel
private theorem cert33 : Span test 11655 11656 := by decide +kernel
private theorem cert35 : Span test 11657 11658 := by decide +kernel
private theorem cert36 : Span test 11658 11659 := by decide +kernel
private theorem cert37 : Span test 11659 11660 := by decide +kernel
private theorem cert38 : Span test 11660 11661 := by decide +kernel
private theorem cert39 : Span test 11661 11662 := by decide +kernel
private theorem cert40 : Span test 11662 11663 := by decide +kernel
private theorem cert41 : Span test 11663 11664 := by decide +kernel
private theorem cert42 : Span test 11664 11665 := by decide +kernel
private theorem cert43 : Span test 11665 11666 := by decide +kernel
private theorem cert44 : Span test 11666 11667 := by decide +kernel
private theorem cert45 : Span test 11667 11668 := by decide +kernel
private theorem cert46 : Span test 11668 11671 := by decide +kernel
private theorem cert47 : Span test 11671 11673 := by decide +kernel
private theorem cert48 : Span test 11673 11674 := by decide +kernel
private theorem cert49 : Span test 11674 11675 := by decide +kernel
private theorem cert50 : Span test 11675 11676 := by decide +kernel
private theorem cert51 : Span test 11676 11681 := by decide +kernel
private theorem cert52 : Span test 11681 11682 := by decide +kernel
private theorem cert53 : Span test 11682 11685 := by decide +kernel
private theorem cert54 : Span test 11685 11686 := by decide +kernel
private theorem cert55 : Span test 11686 11688 := by decide +kernel
private theorem cert56 : Span test 11688 11689 := by decide +kernel
private theorem cert57 : Span test 11689 11691 := by decide +kernel
private theorem cert58 : Span test 11691 11693 := by decide +kernel
private theorem cert59 : Span test 11693 11694 := by decide +kernel
private theorem cert60 : Span test 11694 11695 := by decide +kernel
private theorem cert61 : Span test 11695 11696 := by decide +kernel
private theorem cert62 : Span test 11696 11697 := by decide +kernel
private theorem cert63 : Span test 11697 11698 := by decide +kernel
private theorem cert64 : Span test 11698 11701 := by decide +kernel
private theorem cert65 : Span test 11701 11702 := by decide +kernel
private theorem cert66 : Span test 11702 11703 := by decide +kernel
private theorem cert67 : Span test 11703 11704 := by decide +kernel
private theorem cert68 : Span test 11704 11705 := by decide +kernel
private theorem cert69 : Span test 11705 11706 := by decide +kernel
private theorem cert70 : Span test 11706 11707 := by decide +kernel
private theorem cert71 : Span test 11707 11709 := by decide +kernel
private theorem cert72 : Span test 11709 11711 := by decide +kernel
private theorem cert73 : Span test 11711 11712 := by decide +kernel
private theorem cert74 : Span test 11712 11715 := by decide +kernel
private theorem cert75 : Span test 11715 11717 := by decide +kernel
private theorem cert76 : Span test 11717 11718 := by decide +kernel
private theorem cert77 : Span test 11718 11719 := by decide +kernel
private theorem cert78 : Span test 11719 11731 := by decide +kernel
private theorem cert79 : Span test 11731 11768 := by decide +kernel
private theorem cert80 : Span test 11768 11793 := by decide +kernel
private theorem cert81 : Span test 11793 11812 := by decide +kernel
private theorem cert82 : Span test 11812 11827 := by decide +kernel
private theorem cert83 : Span test 11827 11842 := by decide +kernel
private theorem cert84 : Span test 11842 11845 := by decide +kernel

theorem Pass10 : Holds test 11596 11845 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat (Holds.concat (Holds.concat (Span.holds cert0) (Span.holds cert1)) (Holds.concat (Span.holds cert2) (Holds.concat (Span.holds cert3) (Span.holds cert4)))) (Holds.concat (Holds.concat (Span.holds cert5) (Span.holds cert6)) (Holds.concat (Span.holds cert7) (Holds.concat (Span.holds cert8) (Span.holds cert9))))) (Holds.concat (Holds.concat (Holds.concat (Span.holds cert10) (Span.holds cert11)) (Holds.concat (Span.holds cert12) (Holds.concat (Span.holds cert13) (Span.holds cert14)))) (Holds.concat (Holds.concat (Span.holds cert15) (Holds.concat (Span.holds cert16) (Span.holds cert17))) (Holds.concat (Span.holds cert18) (Holds.concat (Span.holds cert19) (Span.holds cert20)))))) (Holds.concat (Holds.concat (Holds.concat (Holds.concat (Span.holds cert21) (Span.holds cert22)) (Holds.concat (Span.holds cert23) (Holds.concat (Span.holds cert24) (Span.holds cert25)))) (Holds.concat (Holds.concat (Span.holds cert26) (Span.holds cert27)) (Holds.concat (Span.holds cert28) (Holds.concat (Span.holds cert29) (Span.holds cert30))))) (Holds.concat (Holds.concat (Holds.concat (Span.holds cert31) (Span.holds cert32)) (Holds.concat (Span.holds cert33) (Holds.concat (Span.holds peak) (Span.holds cert35)))) (Holds.concat (Holds.concat (Span.holds cert36) (Holds.concat (Span.holds cert37) (Span.holds cert38))) (Holds.concat (Span.holds cert39) (Holds.concat (Span.holds cert40) (Span.holds cert41))))))) (Holds.concat (Holds.concat (Holds.concat (Holds.concat (Holds.concat (Span.holds cert42) (Span.holds cert43)) (Holds.concat (Span.holds cert44) (Holds.concat (Span.holds cert45) (Span.holds cert46)))) (Holds.concat (Holds.concat (Span.holds cert47) (Span.holds cert48)) (Holds.concat (Span.holds cert49) (Holds.concat (Span.holds cert50) (Span.holds cert51))))) (Holds.concat (Holds.concat (Holds.concat (Span.holds cert52) (Span.holds cert53)) (Holds.concat (Span.holds cert54) (Holds.concat (Span.holds cert55) (Span.holds cert56)))) (Holds.concat (Holds.concat (Span.holds cert57) (Holds.concat (Span.holds cert58) (Span.holds cert59))) (Holds.concat (Span.holds cert60) (Holds.concat (Span.holds cert61) (Span.holds cert62)))))) (Holds.concat (Holds.concat (Holds.concat (Holds.concat (Span.holds cert63) (Span.holds cert64)) (Holds.concat (Span.holds cert65) (Holds.concat (Span.holds cert66) (Span.holds cert67)))) (Holds.concat (Holds.concat (Span.holds cert68) (Holds.concat (Span.holds cert69) (Span.holds cert70))) (Holds.concat (Span.holds cert71) (Holds.concat (Span.holds cert72) (Span.holds cert73))))) (Holds.concat (Holds.concat (Holds.concat (Span.holds cert74) (Span.holds cert75)) (Holds.concat (Span.holds cert76) (Holds.concat (Span.holds cert77) (Span.holds cert78)))) (Holds.concat (Holds.concat (Span.holds cert79) (Holds.concat (Span.holds cert80) (Span.holds cert81))) (Holds.concat (Span.holds cert82) (Holds.concat (Span.holds cert83) (Span.holds cert84))))))))

end Sic4.Anchor.Replay.Linear

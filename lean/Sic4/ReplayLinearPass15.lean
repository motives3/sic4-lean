import Sic4.ReplayLinearSpan

/-! Independent kernel checks of consecutive ranges of exact integer identities. -/
namespace Sic4.Anchor.Replay.Linear

set_option Elab.async false
set_option maxHeartbeats 150000000
set_option maxRecDepth 32768

private theorem cert0 : Span test 16500 16514 := by decide +kernel
private theorem cert1 : Span test 16514 16520 := by decide +kernel
private theorem cert2 : Span test 16520 16527 := by decide +kernel
private theorem cert3 : Span test 16527 16531 := by decide +kernel
private theorem cert4 : Span test 16531 16533 := by decide +kernel
private theorem cert5 : Span test 16533 16535 := by decide +kernel
private theorem cert6 : Span test 16535 16542 := by decide +kernel
private theorem cert7 : Span test 16542 16553 := by decide +kernel
private theorem cert8 : Span test 16553 16563 := by decide +kernel
private theorem cert9 : Span test 16563 16570 := by decide +kernel
private theorem cert10 : Span test 16570 16580 := by decide +kernel
private theorem cert11 : Span test 16580 16591 := by decide +kernel
private theorem cert12 : Span test 16591 16596 := by decide +kernel
private theorem cert13 : Span test 16596 16610 := by decide +kernel
private theorem cert14 : Span test 16610 16628 := by decide +kernel
private theorem cert15 : Span test 16628 16637 := by decide +kernel
private theorem cert16 : Span test 16637 16651 := by decide +kernel
private theorem cert17 : Span test 16651 16671 := by decide +kernel
private theorem cert18 : Span test 16671 16687 := by decide +kernel
private theorem cert19 : Span test 16687 16701 := by decide +kernel
private theorem cert20 : Span test 16701 16720 := by decide +kernel
private theorem cert21 : Span test 16720 16735 := by decide +kernel
private theorem cert22 : Span test 16735 16754 := by decide +kernel
private theorem cert23 : Span test 16754 16773 := by decide +kernel
private theorem cert24 : Span test 16773 16792 := by decide +kernel
private theorem cert25 : Span test 16792 16813 := by decide +kernel
private theorem cert26 : Span test 16813 16825 := by decide +kernel
private theorem cert27 : Span test 16825 16836 := by decide +kernel
private theorem cert28 : Span test 16836 16855 := by decide +kernel
private theorem cert29 : Span test 16855 16873 := by decide +kernel
private theorem cert30 : Span test 16873 16895 := by decide +kernel
private theorem cert31 : Span test 16895 16914 := by decide +kernel
private theorem cert32 : Span test 16914 16939 := by decide +kernel
private theorem cert33 : Span test 16939 16946 := by decide +kernel
private theorem cert34 : Span test 16946 16957 := by decide +kernel
private theorem cert35 : Span test 16957 16980 := by decide +kernel
private theorem cert36 : Span test 16980 17001 := by decide +kernel
private theorem cert37 : Span test 17001 17020 := by decide +kernel
private theorem cert38 : Span test 17020 17037 := by decide +kernel
private theorem cert39 : Span test 17037 17052 := by decide +kernel
private theorem cert40 : Span test 17052 17066 := by decide +kernel
private theorem cert41 : Span test 17066 17085 := by decide +kernel
private theorem cert42 : Span test 17085 17105 := by decide +kernel
private theorem cert43 : Span test 17105 17116 := by decide +kernel
private theorem cert44 : Span test 17116 17123 := by decide +kernel
private theorem cert45 : Span test 17123 17138 := by decide +kernel
private theorem cert46 : Span test 17138 17156 := by decide +kernel
private theorem cert47 : Span test 17156 17178 := by decide +kernel
private theorem cert48 : Span test 17178 17193 := by decide +kernel
private theorem cert49 : Span test 17193 17209 := by decide +kernel
private theorem cert50 : Span test 17209 17217 := by decide +kernel
private theorem cert51 : Span test 17217 17233 := by decide +kernel
private theorem cert52 : Span test 17233 17249 := by decide +kernel
private theorem cert53 : Span test 17249 17271 := by decide +kernel
private theorem cert54 : Span test 17271 17288 := by decide +kernel
private theorem cert55 : Span test 17288 17307 := by decide +kernel
private theorem cert56 : Span test 17307 17326 := by decide +kernel
private theorem cert57 : Span test 17326 17345 := by decide +kernel
private theorem cert58 : Span test 17345 17367 := by decide +kernel
private theorem cert59 : Span test 17367 17392 := by decide +kernel
private theorem cert60 : Span test 17392 17418 := by decide +kernel
private theorem cert61 : Span test 17418 17439 := by decide +kernel
private theorem cert62 : Span test 17439 17457 := by decide +kernel
private theorem cert63 : Span test 17457 17468 := by decide +kernel
private theorem cert64 : Span test 17468 17482 := by decide +kernel
private theorem cert65 : Span test 17482 17487 := by decide +kernel
private theorem cert66 : Span test 17487 17502 := by decide +kernel
private theorem cert67 : Span test 17502 17512 := by decide +kernel
private theorem cert68 : Span test 17512 17521 := by decide +kernel
private theorem cert69 : Span test 17521 17534 := by decide +kernel
private theorem cert70 : Span test 17534 17549 := by decide +kernel
private theorem cert71 : Span test 17549 17558 := by decide +kernel
private theorem cert72 : Span test 17558 17568 := by decide +kernel
private theorem cert73 : Span test 17568 17582 := by decide +kernel
private theorem cert74 : Span test 17582 17601 := by decide +kernel
private theorem cert75 : Span test 17601 17617 := by decide +kernel
private theorem cert76 : Span test 17617 17634 := by decide +kernel
private theorem cert77 : Span test 17634 17645 := by decide +kernel
private theorem cert78 : Span test 17645 17663 := by decide +kernel
private theorem cert79 : Span test 17663 17678 := by decide +kernel
private theorem cert80 : Span test 17678 17685 := by decide +kernel
private theorem cert81 : Span test 17685 17691 := by decide +kernel
private theorem cert82 : Span test 17691 17696 := by decide +kernel
private theorem cert83 : Span test 17696 17706 := by decide +kernel
private theorem cert84 : Span test 17706 17717 := by decide +kernel
private theorem cert85 : Span test 17717 17728 := by decide +kernel
private theorem cert86 : Span test 17728 17731 := by decide +kernel
private theorem cert87 : Span test 17731 17738 := by decide +kernel
private theorem cert88 : Span test 17738 17747 := by decide +kernel
private theorem cert89 : Span test 17747 17760 := by decide +kernel
private theorem cert90 : Span test 17760 17772 := by decide +kernel
private theorem cert91 : Span test 17772 17783 := by decide +kernel
private theorem cert92 : Span test 17783 17790 := by decide +kernel
private theorem cert93 : Span test 17790 17796 := by decide +kernel
private theorem cert94 : Span test 17796 17809 := by decide +kernel
private theorem cert95 : Span test 17809 17816 := by decide +kernel
private theorem cert96 : Span test 17816 17827 := by decide +kernel
private theorem cert97 : Span test 17827 17833 := by decide +kernel
private theorem cert98 : Span test 17833 17840 := by decide +kernel
private theorem cert99 : Span test 17840 17851 := by decide +kernel
private theorem cert100 : Span test 17851 17861 := by decide +kernel
private theorem cert101 : Span test 17861 17866 := by decide +kernel
private theorem cert102 : Span test 17866 17869 := by decide +kernel
private theorem cert103 : Span test 17869 17882 := by decide +kernel
private theorem cert104 : Span test 17882 17892 := by decide +kernel
private theorem cert105 : Span test 17892 17904 := by decide +kernel
private theorem cert106 : Span test 17904 17916 := by decide +kernel
private theorem cert107 : Span test 17916 17927 := by decide +kernel
private theorem cert108 : Span test 17927 17936 := by decide +kernel
private theorem cert109 : Span test 17936 17937 := by decide +kernel

theorem Pass15 : Holds test 16500 17937 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat (Holds.concat (Holds.concat (Span.holds cert0) (Holds.concat (Span.holds cert1) (Span.holds cert2))) (Holds.concat (Span.holds cert3) (Holds.concat (Span.holds cert4) (Span.holds cert5)))) (Holds.concat (Holds.concat (Span.holds cert6) (Holds.concat (Span.holds cert7) (Span.holds cert8))) (Holds.concat (Holds.concat (Span.holds cert9) (Span.holds cert10)) (Holds.concat (Span.holds cert11) (Span.holds cert12))))) (Holds.concat (Holds.concat (Holds.concat (Span.holds cert13) (Holds.concat (Span.holds cert14) (Span.holds cert15))) (Holds.concat (Holds.concat (Span.holds cert16) (Span.holds cert17)) (Holds.concat (Span.holds cert18) (Span.holds cert19)))) (Holds.concat (Holds.concat (Span.holds cert20) (Holds.concat (Span.holds cert21) (Span.holds cert22))) (Holds.concat (Holds.concat (Span.holds cert23) (Span.holds cert24)) (Holds.concat (Span.holds cert25) (Span.holds cert26)))))) (Holds.concat (Holds.concat (Holds.concat (Holds.concat (Span.holds cert27) (Holds.concat (Span.holds cert28) (Span.holds cert29))) (Holds.concat (Holds.concat (Span.holds cert30) (Span.holds cert31)) (Holds.concat (Span.holds cert32) (Span.holds cert33)))) (Holds.concat (Holds.concat (Span.holds cert34) (Holds.concat (Span.holds cert35) (Span.holds cert36))) (Holds.concat (Holds.concat (Span.holds cert37) (Span.holds cert38)) (Holds.concat (Span.holds cert39) (Span.holds cert40))))) (Holds.concat (Holds.concat (Holds.concat (Span.holds cert41) (Holds.concat (Span.holds cert42) (Span.holds cert43))) (Holds.concat (Holds.concat (Span.holds cert44) (Span.holds cert45)) (Holds.concat (Span.holds cert46) (Span.holds cert47)))) (Holds.concat (Holds.concat (Span.holds cert48) (Holds.concat (Span.holds cert49) (Span.holds cert50))) (Holds.concat (Holds.concat (Span.holds cert51) (Span.holds cert52)) (Holds.concat (Span.holds cert53) (Span.holds cert54))))))) (Holds.concat (Holds.concat (Holds.concat (Holds.concat (Holds.concat (Span.holds cert55) (Holds.concat (Span.holds cert56) (Span.holds cert57))) (Holds.concat (Span.holds cert58) (Holds.concat (Span.holds cert59) (Span.holds cert60)))) (Holds.concat (Holds.concat (Span.holds cert61) (Holds.concat (Span.holds cert62) (Span.holds cert63))) (Holds.concat (Holds.concat (Span.holds cert64) (Span.holds cert65)) (Holds.concat (Span.holds cert66) (Span.holds cert67))))) (Holds.concat (Holds.concat (Holds.concat (Span.holds cert68) (Holds.concat (Span.holds cert69) (Span.holds cert70))) (Holds.concat (Holds.concat (Span.holds cert71) (Span.holds cert72)) (Holds.concat (Span.holds cert73) (Span.holds cert74)))) (Holds.concat (Holds.concat (Span.holds cert75) (Holds.concat (Span.holds cert76) (Span.holds cert77))) (Holds.concat (Holds.concat (Span.holds cert78) (Span.holds cert79)) (Holds.concat (Span.holds cert80) (Span.holds cert81)))))) (Holds.concat (Holds.concat (Holds.concat (Holds.concat (Span.holds cert82) (Holds.concat (Span.holds cert83) (Span.holds cert84))) (Holds.concat (Holds.concat (Span.holds cert85) (Span.holds cert86)) (Holds.concat (Span.holds cert87) (Span.holds cert88)))) (Holds.concat (Holds.concat (Span.holds cert89) (Holds.concat (Span.holds cert90) (Span.holds cert91))) (Holds.concat (Holds.concat (Span.holds cert92) (Span.holds cert93)) (Holds.concat (Span.holds cert94) (Span.holds cert95))))) (Holds.concat (Holds.concat (Holds.concat (Span.holds cert96) (Holds.concat (Span.holds cert97) (Span.holds cert98))) (Holds.concat (Holds.concat (Span.holds cert99) (Span.holds cert100)) (Holds.concat (Span.holds cert101) (Span.holds cert102)))) (Holds.concat (Holds.concat (Span.holds cert103) (Holds.concat (Span.holds cert104) (Span.holds cert105))) (Holds.concat (Holds.concat (Span.holds cert106) (Span.holds cert107)) (Holds.concat (Span.holds cert108) (Span.holds cert109))))))))

end Sic4.Anchor.Replay.Linear

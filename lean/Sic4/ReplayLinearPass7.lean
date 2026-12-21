import Sic4.ReplayLinearSpan

/-! Independent kernel checks of consecutive ranges of exact integer identities. -/
namespace Sic4.Anchor.Replay.Linear

set_option Elab.async false
set_option maxHeartbeats 150000000
set_option maxRecDepth 32768

private theorem cert0 : Span test 10614 10622 := by decide +kernel
private theorem cert1 : Span test 10622 10631 := by decide +kernel
private theorem cert2 : Span test 10631 10636 := by decide +kernel
private theorem cert3 : Span test 10636 10642 := by decide +kernel
private theorem cert4 : Span test 10642 10652 := by decide +kernel
private theorem cert5 : Span test 10652 10668 := by decide +kernel
private theorem cert6 : Span test 10668 10683 := by decide +kernel
private theorem cert7 : Span test 10683 10696 := by decide +kernel
private theorem cert8 : Span test 10696 10704 := by decide +kernel
private theorem cert9 : Span test 10704 10711 := by decide +kernel
private theorem cert10 : Span test 10711 10715 := by decide +kernel
private theorem cert11 : Span test 10715 10719 := by decide +kernel
private theorem cert12 : Span test 10719 10724 := by decide +kernel
private theorem cert13 : Span test 10724 10729 := by decide +kernel
private theorem cert14 : Span test 10729 10736 := by decide +kernel
private theorem cert15 : Span test 10736 10740 := by decide +kernel
private theorem cert16 : Span test 10740 10743 := by decide +kernel
private theorem cert17 : Span test 10743 10746 := by decide +kernel
private theorem cert18 : Span test 10746 10750 := by decide +kernel
private theorem cert19 : Span test 10750 10754 := by decide +kernel
private theorem cert20 : Span test 10754 10758 := by decide +kernel
private theorem cert21 : Span test 10758 10760 := by decide +kernel
private theorem cert22 : Span test 10760 10764 := by decide +kernel
private theorem cert23 : Span test 10764 10767 := by decide +kernel
private theorem cert24 : Span test 10767 10770 := by decide +kernel
private theorem cert25 : Span test 10770 10780 := by decide +kernel
private theorem cert26 : Span test 10780 10791 := by decide +kernel
private theorem cert27 : Span test 10791 10794 := by decide +kernel
private theorem cert28 : Span test 10794 10806 := by decide +kernel
private theorem cert29 : Span test 10806 10813 := by decide +kernel
private theorem cert30 : Span test 10813 10818 := by decide +kernel
private theorem cert31 : Span test 10818 10820 := by decide +kernel
private theorem cert32 : Span test 10820 10822 := by decide +kernel
private theorem cert33 : Span test 10822 10824 := by decide +kernel
private theorem cert34 : Span test 10824 10826 := by decide +kernel
private theorem cert35 : Span test 10826 10830 := by decide +kernel
private theorem cert36 : Span test 10830 10832 := by decide +kernel
private theorem cert37 : Span test 10832 10834 := by decide +kernel
private theorem cert38 : Span test 10834 10838 := by decide +kernel
private theorem cert39 : Span test 10838 10844 := by decide +kernel
private theorem cert40 : Span test 10844 10849 := by decide +kernel
private theorem cert41 : Span test 10849 10851 := by decide +kernel
private theorem cert42 : Span test 10851 10855 := by decide +kernel
private theorem cert43 : Span test 10855 10857 := by decide +kernel
private theorem cert44 : Span test 10857 10859 := by decide +kernel
private theorem cert45 : Span test 10859 10861 := by decide +kernel
private theorem cert46 : Span test 10861 10865 := by decide +kernel
private theorem cert47 : Span test 10865 10870 := by decide +kernel
private theorem cert48 : Span test 10870 10873 := by decide +kernel
private theorem cert49 : Span test 10873 10875 := by decide +kernel
private theorem cert50 : Span test 10875 10880 := by decide +kernel
private theorem cert51 : Span test 10880 10882 := by decide +kernel

theorem Pass7 : Holds test 10614 10882 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat (Holds.concat (Span.holds cert0) (Holds.concat (Span.holds cert1) (Span.holds cert2))) (Holds.concat (Span.holds cert3) (Holds.concat (Span.holds cert4) (Span.holds cert5)))) (Holds.concat (Holds.concat (Span.holds cert6) (Holds.concat (Span.holds cert7) (Span.holds cert8))) (Holds.concat (Holds.concat (Span.holds cert9) (Span.holds cert10)) (Holds.concat (Span.holds cert11) (Span.holds cert12))))) (Holds.concat (Holds.concat (Holds.concat (Span.holds cert13) (Holds.concat (Span.holds cert14) (Span.holds cert15))) (Holds.concat (Span.holds cert16) (Holds.concat (Span.holds cert17) (Span.holds cert18)))) (Holds.concat (Holds.concat (Span.holds cert19) (Holds.concat (Span.holds cert20) (Span.holds cert21))) (Holds.concat (Holds.concat (Span.holds cert22) (Span.holds cert23)) (Holds.concat (Span.holds cert24) (Span.holds cert25)))))) (Holds.concat (Holds.concat (Holds.concat (Holds.concat (Span.holds cert26) (Holds.concat (Span.holds cert27) (Span.holds cert28))) (Holds.concat (Span.holds cert29) (Holds.concat (Span.holds cert30) (Span.holds cert31)))) (Holds.concat (Holds.concat (Span.holds cert32) (Holds.concat (Span.holds cert33) (Span.holds cert34))) (Holds.concat (Holds.concat (Span.holds cert35) (Span.holds cert36)) (Holds.concat (Span.holds cert37) (Span.holds cert38))))) (Holds.concat (Holds.concat (Holds.concat (Span.holds cert39) (Holds.concat (Span.holds cert40) (Span.holds cert41))) (Holds.concat (Span.holds cert42) (Holds.concat (Span.holds cert43) (Span.holds cert44)))) (Holds.concat (Holds.concat (Span.holds cert45) (Holds.concat (Span.holds cert46) (Span.holds cert47))) (Holds.concat (Holds.concat (Span.holds cert48) (Span.holds cert49)) (Holds.concat (Span.holds cert50) (Span.holds cert51)))))))

end Sic4.Anchor.Replay.Linear

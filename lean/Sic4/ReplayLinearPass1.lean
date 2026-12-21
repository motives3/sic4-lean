import Sic4.ReplayLinearSpan

/-! Independent kernel checks of consecutive ranges of exact integer identities. -/
namespace Sic4.Anchor.Replay.Linear

set_option Elab.async false
set_option maxHeartbeats 150000000
set_option maxRecDepth 32768

private theorem cert0 : Span test 1700 1737 := by decide +kernel
private theorem cert1 : Span test 1737 1771 := by decide +kernel
private theorem cert2 : Span test 1771 1805 := by decide +kernel
private theorem cert3 : Span test 1805 1839 := by decide +kernel
private theorem cert4 : Span test 1839 1870 := by decide +kernel
private theorem cert5 : Span test 1870 1903 := by decide +kernel
private theorem cert6 : Span test 1903 1936 := by decide +kernel
private theorem cert7 : Span test 1936 1965 := by decide +kernel
private theorem cert8 : Span test 1965 1995 := by decide +kernel
private theorem cert9 : Span test 1995 2024 := by decide +kernel
private theorem cert10 : Span test 2024 2054 := by decide +kernel
private theorem cert11 : Span test 2054 2082 := by decide +kernel
private theorem cert12 : Span test 2082 2108 := by decide +kernel
private theorem cert13 : Span test 2108 2134 := by decide +kernel
private theorem cert14 : Span test 2134 2160 := by decide +kernel
private theorem cert15 : Span test 2160 2185 := by decide +kernel
private theorem cert16 : Span test 2185 2210 := by decide +kernel
private theorem cert17 : Span test 2210 2234 := by decide +kernel
private theorem cert18 : Span test 2234 2257 := by decide +kernel
private theorem cert19 : Span test 2257 2280 := by decide +kernel
private theorem cert20 : Span test 2280 2307 := by decide +kernel
private theorem cert21 : Span test 2307 2349 := by decide +kernel
private theorem cert22 : Span test 2349 2386 := by decide +kernel
private theorem cert23 : Span test 2386 2415 := by decide +kernel
private theorem cert24 : Span test 2415 2443 := by decide +kernel
private theorem cert25 : Span test 2443 2469 := by decide +kernel
private theorem cert26 : Span test 2469 2495 := by decide +kernel
private theorem cert27 : Span test 2495 2520 := by decide +kernel
private theorem cert28 : Span test 2520 2544 := by decide +kernel
private theorem cert29 : Span test 2544 2567 := by decide +kernel
private theorem cert30 : Span test 2567 2590 := by decide +kernel
private theorem cert31 : Span test 2590 2612 := by decide +kernel
private theorem cert32 : Span test 2612 2633 := by decide +kernel
private theorem cert33 : Span test 2633 2653 := by decide +kernel
private theorem cert34 : Span test 2653 2672 := by decide +kernel
private theorem cert35 : Span test 2672 2690 := by decide +kernel
private theorem cert36 : Span test 2690 2768 := by decide +kernel
private theorem cert37 : Span test 2768 2845 := by decide +kernel
private theorem cert38 : Span test 2845 2917 := by decide +kernel
private theorem cert39 : Span test 2917 2983 := by decide +kernel
private theorem cert40 : Span test 2983 3043 := by decide +kernel
private theorem cert41 : Span test 3043 3093 := by decide +kernel
private theorem cert42 : Span test 3093 3139 := by decide +kernel
private theorem cert43 : Span test 3139 3178 := by decide +kernel
private theorem cert44 : Span test 3178 3236 := by decide +kernel
private theorem cert45 : Span test 3236 3315 := by decide +kernel
private theorem cert46 : Span test 3315 3385 := by decide +kernel
private theorem cert47 : Span test 3385 3451 := by decide +kernel
private theorem cert48 : Span test 3451 3513 := by decide +kernel
private theorem cert49 : Span test 3513 3573 := by decide +kernel
private theorem cert50 : Span test 3573 3630 := by decide +kernel
private theorem cert51 : Span test 3630 3685 := by decide +kernel
private theorem cert52 : Span test 3685 3739 := by decide +kernel
private theorem cert53 : Span test 3739 3792 := by decide +kernel
private theorem cert54 : Span test 3792 3844 := by decide +kernel
private theorem cert55 : Span test 3844 3893 := by decide +kernel
private theorem cert56 : Span test 3893 3943 := by decide +kernel
private theorem cert57 : Span test 3943 3992 := by decide +kernel
private theorem cert58 : Span test 3992 4040 := by decide +kernel
private theorem cert59 : Span test 4040 4087 := by decide +kernel
private theorem cert60 : Span test 4087 4128 := by decide +kernel
private theorem cert61 : Span test 4128 4172 := by decide +kernel
private theorem cert62 : Span test 4172 4200 := by decide +kernel

theorem Pass1 : Holds test 1700 4200 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat (Holds.concat (Span.holds cert0) (Holds.concat (Span.holds cert1) (Span.holds cert2))) (Holds.concat (Holds.concat (Span.holds cert3) (Span.holds cert4)) (Holds.concat (Span.holds cert5) (Span.holds cert6)))) (Holds.concat (Holds.concat (Holds.concat (Span.holds cert7) (Span.holds cert8)) (Holds.concat (Span.holds cert9) (Span.holds cert10))) (Holds.concat (Holds.concat (Span.holds cert11) (Span.holds cert12)) (Holds.concat (Span.holds cert13) (Span.holds cert14))))) (Holds.concat (Holds.concat (Holds.concat (Holds.concat (Span.holds cert15) (Span.holds cert16)) (Holds.concat (Span.holds cert17) (Span.holds cert18))) (Holds.concat (Holds.concat (Span.holds cert19) (Span.holds cert20)) (Holds.concat (Span.holds cert21) (Span.holds cert22)))) (Holds.concat (Holds.concat (Holds.concat (Span.holds cert23) (Span.holds cert24)) (Holds.concat (Span.holds cert25) (Span.holds cert26))) (Holds.concat (Holds.concat (Span.holds cert27) (Span.holds cert28)) (Holds.concat (Span.holds cert29) (Span.holds cert30)))))) (Holds.concat (Holds.concat (Holds.concat (Holds.concat (Holds.concat (Span.holds cert31) (Span.holds cert32)) (Holds.concat (Span.holds cert33) (Span.holds cert34))) (Holds.concat (Holds.concat (Span.holds cert35) (Span.holds cert36)) (Holds.concat (Span.holds cert37) (Span.holds cert38)))) (Holds.concat (Holds.concat (Holds.concat (Span.holds cert39) (Span.holds cert40)) (Holds.concat (Span.holds cert41) (Span.holds cert42))) (Holds.concat (Holds.concat (Span.holds cert43) (Span.holds cert44)) (Holds.concat (Span.holds cert45) (Span.holds cert46))))) (Holds.concat (Holds.concat (Holds.concat (Holds.concat (Span.holds cert47) (Span.holds cert48)) (Holds.concat (Span.holds cert49) (Span.holds cert50))) (Holds.concat (Holds.concat (Span.holds cert51) (Span.holds cert52)) (Holds.concat (Span.holds cert53) (Span.holds cert54)))) (Holds.concat (Holds.concat (Holds.concat (Span.holds cert55) (Span.holds cert56)) (Holds.concat (Span.holds cert57) (Span.holds cert58))) (Holds.concat (Holds.concat (Span.holds cert59) (Span.holds cert60)) (Holds.concat (Span.holds cert61) (Span.holds cert62)))))))

end Sic4.Anchor.Replay.Linear

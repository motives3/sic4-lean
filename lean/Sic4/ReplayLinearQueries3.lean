import Sic4.ReplayLinearSpan
import Sic4.ReplayLinearTarget

/-! Independent kernel checks of consecutive ranges of exact integer identities. -/
namespace Sic4.Anchor.Replay.Linear

set_option Elab.async false
set_option maxHeartbeats 150000000
set_option maxRecDepth 32768

private theorem cert0 : Span finalTest 8850 8893 := by decide +kernel
private theorem cert1 : Span finalTest 8893 8937 := by decide +kernel
private theorem cert2 : Span finalTest 8937 8979 := by decide +kernel
private theorem cert3 : Span finalTest 8979 9012 := by decide +kernel
private theorem cert4 : Span finalTest 9012 9057 := by decide +kernel
private theorem cert5 : Span finalTest 9057 9099 := by decide +kernel
private theorem cert6 : Span finalTest 9099 9129 := by decide +kernel
private theorem cert7 : Span finalTest 9129 9155 := by decide +kernel
private theorem cert8 : Span finalTest 9155 9186 := by decide +kernel
private theorem cert9 : Span finalTest 9186 9221 := by decide +kernel
private theorem cert10 : Span finalTest 9221 9257 := by decide +kernel
private theorem cert11 : Span finalTest 9257 9289 := by decide +kernel
private theorem cert12 : Span finalTest 9289 9319 := by decide +kernel
private theorem cert13 : Span finalTest 9319 9365 := by decide +kernel
private theorem cert14 : Span finalTest 9365 9397 := by decide +kernel
private theorem cert15 : Span finalTest 9397 9424 := by decide +kernel
private theorem cert16 : Span finalTest 9424 9443 := by decide +kernel
private theorem cert17 : Span finalTest 9443 9480 := by decide +kernel
private theorem cert18 : Span finalTest 9480 9516 := by decide +kernel
private theorem cert19 : Span finalTest 9516 9550 := by decide +kernel
private theorem cert20 : Span finalTest 9550 9583 := by decide +kernel
private theorem cert21 : Span finalTest 9583 9616 := by decide +kernel
private theorem cert22 : Span finalTest 9616 9647 := by decide +kernel
private theorem cert23 : Span finalTest 9647 9667 := by decide +kernel
private theorem cert24 : Span finalTest 9667 9695 := by decide +kernel
private theorem cert25 : Span finalTest 9695 9726 := by decide +kernel
private theorem cert26 : Span finalTest 9726 9761 := by decide +kernel
private theorem cert27 : Span finalTest 9761 9787 := by decide +kernel
private theorem cert28 : Span finalTest 9787 9821 := by decide +kernel
private theorem cert29 : Span finalTest 9821 9857 := by decide +kernel
private theorem cert30 : Span finalTest 9857 9887 := by decide +kernel
private theorem cert31 : Span finalTest 9887 9909 := by decide +kernel
private theorem cert32 : Span finalTest 9909 9941 := by decide +kernel
private theorem cert33 : Span finalTest 9941 9972 := by decide +kernel
private theorem cert34 : Span finalTest 9972 10003 := by decide +kernel
private theorem cert35 : Span finalTest 10003 10025 := by decide +kernel
private theorem cert36 : Span finalTest 10025 10054 := by decide +kernel
private theorem cert37 : Span finalTest 10054 10118 := by decide +kernel
private theorem cert38 : Span finalTest 10118 10158 := by decide +kernel
private theorem cert39 : Span finalTest 10158 10192 := by decide +kernel
private theorem cert40 : Span finalTest 10192 10226 := by decide +kernel
private theorem cert41 : Span finalTest 10226 10262 := by decide +kernel
private theorem cert42 : Span finalTest 10262 10293 := by decide +kernel
private theorem cert43 : Span finalTest 10293 10317 := by decide +kernel
private theorem cert44 : Span finalTest 10317 10339 := by decide +kernel
private theorem cert45 : Span finalTest 10339 10365 := by decide +kernel
private theorem cert46 : Span finalTest 10365 10412 := by decide +kernel
private theorem cert47 : Span finalTest 10412 10448 := by decide +kernel
private theorem cert48 : Span finalTest 10448 10487 := by decide +kernel
private theorem cert49 : Span finalTest 10487 10531 := by decide +kernel
private theorem cert50 : Span finalTest 10531 10561 := by decide +kernel
private theorem cert51 : Span finalTest 10561 10599 := by decide +kernel
private theorem cert52 : Span finalTest 10599 10636 := by decide +kernel
private theorem cert53 : Span finalTest 10636 10655 := by decide +kernel
private theorem cert54 : Span finalTest 10655 10687 := by decide +kernel
private theorem cert55 : Span finalTest 10687 10720 := by decide +kernel
private theorem cert56 : Span finalTest 10720 10746 := by decide +kernel
private theorem cert57 : Span finalTest 10746 10773 := by decide +kernel
private theorem cert58 : Span finalTest 10773 10844 := by decide +kernel
private theorem cert59 : Span finalTest 10844 10894 := by decide +kernel
private theorem cert60 : Span finalTest 10894 10930 := by decide +kernel
private theorem cert61 : Span finalTest 10930 10970 := by decide +kernel
private theorem cert62 : Span finalTest 10970 11010 := by decide +kernel
private theorem cert63 : Span finalTest 11010 11046 := by decide +kernel
private theorem cert64 : Span finalTest 11046 11078 := by decide +kernel
private theorem cert65 : Span finalTest 11078 11098 := by decide +kernel
private theorem cert66 : Span finalTest 11098 11125 := by decide +kernel
private theorem cert67 : Span finalTest 11125 11156 := by decide +kernel
private theorem cert68 : Span finalTest 11156 11177 := by decide +kernel
private theorem cert69 : Span finalTest 11177 11208 := by decide +kernel
private theorem cert70 : Span finalTest 11208 11244 := by decide +kernel
private theorem cert71 : Span finalTest 11244 11259 := by decide +kernel
private theorem cert72 : Span finalTest 11259 11304 := by decide +kernel
private theorem cert73 : Span finalTest 11304 11359 := by decide +kernel
private theorem cert74 : Span finalTest 11359 11407 := by decide +kernel
private theorem cert75 : Span finalTest 11407 11448 := by decide +kernel
private theorem cert76 : Span finalTest 11448 11519 := by decide +kernel
private theorem cert77 : Span finalTest 11519 11566 := by decide +kernel
private theorem cert78 : Span finalTest 11566 11602 := by decide +kernel
private theorem cert79 : Span finalTest 11602 11640 := by decide +kernel
private theorem cert80 : Span finalTest 11640 11671 := by decide +kernel
private theorem cert81 : Span finalTest 11671 11724 := by decide +kernel
private theorem cert82 : Span finalTest 11724 11791 := by decide +kernel
private theorem cert83 : Span finalTest 11791 11792 := by decide +kernel

theorem Queries3 : Holds finalTest 8850 11792 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat (Holds.concat (Holds.concat (Span.holds cert0) (Span.holds cert1)) (Holds.concat (Span.holds cert2) (Holds.concat (Span.holds cert3) (Span.holds cert4)))) (Holds.concat (Holds.concat (Span.holds cert5) (Span.holds cert6)) (Holds.concat (Span.holds cert7) (Holds.concat (Span.holds cert8) (Span.holds cert9))))) (Holds.concat (Holds.concat (Holds.concat (Span.holds cert10) (Span.holds cert11)) (Holds.concat (Span.holds cert12) (Holds.concat (Span.holds cert13) (Span.holds cert14)))) (Holds.concat (Holds.concat (Span.holds cert15) (Holds.concat (Span.holds cert16) (Span.holds cert17))) (Holds.concat (Span.holds cert18) (Holds.concat (Span.holds cert19) (Span.holds cert20)))))) (Holds.concat (Holds.concat (Holds.concat (Holds.concat (Span.holds cert21) (Span.holds cert22)) (Holds.concat (Span.holds cert23) (Holds.concat (Span.holds cert24) (Span.holds cert25)))) (Holds.concat (Holds.concat (Span.holds cert26) (Span.holds cert27)) (Holds.concat (Span.holds cert28) (Holds.concat (Span.holds cert29) (Span.holds cert30))))) (Holds.concat (Holds.concat (Holds.concat (Span.holds cert31) (Span.holds cert32)) (Holds.concat (Span.holds cert33) (Holds.concat (Span.holds cert34) (Span.holds cert35)))) (Holds.concat (Holds.concat (Span.holds cert36) (Holds.concat (Span.holds cert37) (Span.holds cert38))) (Holds.concat (Span.holds cert39) (Holds.concat (Span.holds cert40) (Span.holds cert41))))))) (Holds.concat (Holds.concat (Holds.concat (Holds.concat (Holds.concat (Span.holds cert42) (Span.holds cert43)) (Holds.concat (Span.holds cert44) (Holds.concat (Span.holds cert45) (Span.holds cert46)))) (Holds.concat (Holds.concat (Span.holds cert47) (Span.holds cert48)) (Holds.concat (Span.holds cert49) (Holds.concat (Span.holds cert50) (Span.holds cert51))))) (Holds.concat (Holds.concat (Holds.concat (Span.holds cert52) (Span.holds cert53)) (Holds.concat (Span.holds cert54) (Holds.concat (Span.holds cert55) (Span.holds cert56)))) (Holds.concat (Holds.concat (Span.holds cert57) (Holds.concat (Span.holds cert58) (Span.holds cert59))) (Holds.concat (Span.holds cert60) (Holds.concat (Span.holds cert61) (Span.holds cert62)))))) (Holds.concat (Holds.concat (Holds.concat (Holds.concat (Span.holds cert63) (Span.holds cert64)) (Holds.concat (Span.holds cert65) (Holds.concat (Span.holds cert66) (Span.holds cert67)))) (Holds.concat (Holds.concat (Span.holds cert68) (Span.holds cert69)) (Holds.concat (Span.holds cert70) (Holds.concat (Span.holds cert71) (Span.holds cert72))))) (Holds.concat (Holds.concat (Holds.concat (Span.holds cert73) (Span.holds cert74)) (Holds.concat (Span.holds cert75) (Holds.concat (Span.holds cert76) (Span.holds cert77)))) (Holds.concat (Holds.concat (Span.holds cert78) (Holds.concat (Span.holds cert79) (Span.holds cert80))) (Holds.concat (Span.holds cert81) (Holds.concat (Span.holds cert82) (Span.holds cert83))))))))

end Sic4.Anchor.Replay.Linear

import Sic4.ReplayLinearSpan

/-! Independent kernel checks of consecutive ranges of exact integer identities. -/
namespace Sic4.Anchor.Replay.Linear

set_option Elab.async false
set_option maxHeartbeats 150000000
set_option maxRecDepth 32768

private theorem cert0 : Span test 10882 10890 := by decide +kernel
private theorem cert1 : Span test 10890 10898 := by decide +kernel
private theorem cert2 : Span test 10898 10902 := by decide +kernel
private theorem cert3 : Span test 10902 10905 := by decide +kernel
private theorem cert4 : Span test 10905 10909 := by decide +kernel
private theorem cert5 : Span test 10909 10913 := by decide +kernel
private theorem cert6 : Span test 10913 10917 := by decide +kernel
private theorem cert7 : Span test 10917 10923 := by decide +kernel
private theorem cert8 : Span test 10923 10933 := by decide +kernel
private theorem cert9 : Span test 10933 10944 := by decide +kernel
private theorem cert10 : Span test 10944 10946 := by decide +kernel
private theorem cert11 : Span test 10946 10949 := by decide +kernel
private theorem cert12 : Span test 10949 10951 := by decide +kernel
private theorem cert13 : Span test 10951 10954 := by decide +kernel
private theorem cert14 : Span test 10954 10959 := by decide +kernel
private theorem cert15 : Span test 10959 10965 := by decide +kernel
private theorem cert16 : Span test 10965 10970 := by decide +kernel
private theorem cert17 : Span test 10970 10972 := by decide +kernel
private theorem cert18 : Span test 10972 10975 := by decide +kernel
private theorem cert19 : Span test 10975 10980 := by decide +kernel
private theorem cert20 : Span test 10980 10985 := by decide +kernel
private theorem cert21 : Span test 10985 10987 := by decide +kernel
private theorem cert22 : Span test 10987 10992 := by decide +kernel
private theorem cert23 : Span test 10992 10998 := by decide +kernel
private theorem cert24 : Span test 10998 11000 := by decide +kernel
private theorem cert25 : Span test 11000 11002 := by decide +kernel
private theorem cert26 : Span test 11002 11007 := by decide +kernel
private theorem cert27 : Span test 11007 11022 := by decide +kernel
private theorem cert28 : Span test 11022 11026 := by decide +kernel
private theorem cert29 : Span test 11026 11029 := by decide +kernel
private theorem cert30 : Span test 11029 11036 := by decide +kernel
private theorem cert31 : Span test 11036 11047 := by decide +kernel
private theorem cert32 : Span test 11047 11055 := by decide +kernel
private theorem cert33 : Span test 11055 11064 := by decide +kernel
private theorem cert34 : Span test 11064 11067 := by decide +kernel
private theorem cert35 : Span test 11067 11070 := by decide +kernel
private theorem cert36 : Span test 11070 11074 := by decide +kernel
private theorem cert37 : Span test 11074 11076 := by decide +kernel
private theorem cert38 : Span test 11076 11078 := by decide +kernel
private theorem cert39 : Span test 11078 11081 := by decide +kernel
private theorem cert40 : Span test 11081 11084 := by decide +kernel
private theorem cert41 : Span test 11084 11086 := by decide +kernel
private theorem cert42 : Span test 11086 11088 := by decide +kernel
private theorem cert43 : Span test 11088 11089 := by decide +kernel
private theorem cert44 : Span test 11089 11090 := by decide +kernel
private theorem cert45 : Span test 11090 11091 := by decide +kernel
private theorem cert46 : Span test 11091 11093 := by decide +kernel
private theorem cert47 : Span test 11093 11095 := by decide +kernel
private theorem cert48 : Span test 11095 11098 := by decide +kernel
private theorem cert49 : Span test 11098 11100 := by decide +kernel
private theorem cert50 : Span test 11100 11102 := by decide +kernel
private theorem cert51 : Span test 11102 11104 := by decide +kernel
private theorem cert52 : Span test 11104 11107 := by decide +kernel
private theorem cert53 : Span test 11107 11110 := by decide +kernel
private theorem cert54 : Span test 11110 11115 := by decide +kernel
private theorem cert55 : Span test 11115 11116 := by decide +kernel
private theorem cert56 : Span test 11116 11121 := by decide +kernel
private theorem cert57 : Span test 11121 11122 := by decide +kernel
private theorem cert58 : Span test 11122 11124 := by decide +kernel
private theorem cert59 : Span test 11124 11126 := by decide +kernel
private theorem cert60 : Span test 11126 11128 := by decide +kernel
private theorem cert61 : Span test 11128 11134 := by decide +kernel
private theorem cert62 : Span test 11134 11139 := by decide +kernel
private theorem cert63 : Span test 11139 11142 := by decide +kernel
private theorem cert64 : Span test 11142 11143 := by decide +kernel
private theorem cert65 : Span test 11143 11146 := by decide +kernel
private theorem cert66 : Span test 11146 11148 := by decide +kernel
private theorem cert67 : Span test 11148 11156 := by decide +kernel
private theorem cert68 : Span test 11156 11161 := by decide +kernel
private theorem cert69 : Span test 11161 11163 := by decide +kernel
private theorem cert70 : Span test 11163 11166 := by decide +kernel
private theorem cert71 : Span test 11166 11173 := by decide +kernel
private theorem cert72 : Span test 11173 11175 := by decide +kernel
private theorem cert73 : Span test 11175 11181 := by decide +kernel
private theorem cert74 : Span test 11181 11184 := by decide +kernel
private theorem cert75 : Span test 11184 11186 := by decide +kernel
private theorem cert76 : Span test 11186 11188 := by decide +kernel
private theorem cert77 : Span test 11188 11189 := by decide +kernel
private theorem cert78 : Span test 11189 11192 := by decide +kernel
private theorem cert79 : Span test 11192 11195 := by decide +kernel
private theorem cert80 : Span test 11195 11196 := by decide +kernel
private theorem cert81 : Span test 11196 11200 := by decide +kernel
private theorem cert82 : Span test 11200 11202 := by decide +kernel
private theorem cert83 : Span test 11202 11205 := by decide +kernel
private theorem cert84 : Span test 11205 11208 := by decide +kernel
private theorem cert85 : Span test 11208 11213 := by decide +kernel
private theorem cert86 : Span test 11213 11216 := by decide +kernel
private theorem cert87 : Span test 11216 11218 := by decide +kernel

theorem Pass8 : Holds test 10882 11218 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat (Holds.concat (Holds.concat (Span.holds cert0) (Span.holds cert1)) (Holds.concat (Span.holds cert2) (Holds.concat (Span.holds cert3) (Span.holds cert4)))) (Holds.concat (Holds.concat (Span.holds cert5) (Holds.concat (Span.holds cert6) (Span.holds cert7))) (Holds.concat (Span.holds cert8) (Holds.concat (Span.holds cert9) (Span.holds cert10))))) (Holds.concat (Holds.concat (Holds.concat (Span.holds cert11) (Span.holds cert12)) (Holds.concat (Span.holds cert13) (Holds.concat (Span.holds cert14) (Span.holds cert15)))) (Holds.concat (Holds.concat (Span.holds cert16) (Holds.concat (Span.holds cert17) (Span.holds cert18))) (Holds.concat (Span.holds cert19) (Holds.concat (Span.holds cert20) (Span.holds cert21)))))) (Holds.concat (Holds.concat (Holds.concat (Holds.concat (Span.holds cert22) (Span.holds cert23)) (Holds.concat (Span.holds cert24) (Holds.concat (Span.holds cert25) (Span.holds cert26)))) (Holds.concat (Holds.concat (Span.holds cert27) (Holds.concat (Span.holds cert28) (Span.holds cert29))) (Holds.concat (Span.holds cert30) (Holds.concat (Span.holds cert31) (Span.holds cert32))))) (Holds.concat (Holds.concat (Holds.concat (Span.holds cert33) (Span.holds cert34)) (Holds.concat (Span.holds cert35) (Holds.concat (Span.holds cert36) (Span.holds cert37)))) (Holds.concat (Holds.concat (Span.holds cert38) (Holds.concat (Span.holds cert39) (Span.holds cert40))) (Holds.concat (Span.holds cert41) (Holds.concat (Span.holds cert42) (Span.holds cert43))))))) (Holds.concat (Holds.concat (Holds.concat (Holds.concat (Holds.concat (Span.holds cert44) (Span.holds cert45)) (Holds.concat (Span.holds cert46) (Holds.concat (Span.holds cert47) (Span.holds cert48)))) (Holds.concat (Holds.concat (Span.holds cert49) (Holds.concat (Span.holds cert50) (Span.holds cert51))) (Holds.concat (Span.holds cert52) (Holds.concat (Span.holds cert53) (Span.holds cert54))))) (Holds.concat (Holds.concat (Holds.concat (Span.holds cert55) (Span.holds cert56)) (Holds.concat (Span.holds cert57) (Holds.concat (Span.holds cert58) (Span.holds cert59)))) (Holds.concat (Holds.concat (Span.holds cert60) (Holds.concat (Span.holds cert61) (Span.holds cert62))) (Holds.concat (Span.holds cert63) (Holds.concat (Span.holds cert64) (Span.holds cert65)))))) (Holds.concat (Holds.concat (Holds.concat (Holds.concat (Span.holds cert66) (Span.holds cert67)) (Holds.concat (Span.holds cert68) (Holds.concat (Span.holds cert69) (Span.holds cert70)))) (Holds.concat (Holds.concat (Span.holds cert71) (Holds.concat (Span.holds cert72) (Span.holds cert73))) (Holds.concat (Span.holds cert74) (Holds.concat (Span.holds cert75) (Span.holds cert76))))) (Holds.concat (Holds.concat (Holds.concat (Span.holds cert77) (Span.holds cert78)) (Holds.concat (Span.holds cert79) (Holds.concat (Span.holds cert80) (Span.holds cert81)))) (Holds.concat (Holds.concat (Span.holds cert82) (Holds.concat (Span.holds cert83) (Span.holds cert84))) (Holds.concat (Span.holds cert85) (Holds.concat (Span.holds cert86) (Span.holds cert87))))))))

end Sic4.Anchor.Replay.Linear

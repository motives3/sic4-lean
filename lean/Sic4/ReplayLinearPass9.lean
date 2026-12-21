import Sic4.ReplayLinearSpan

/-! Independent kernel checks of consecutive ranges of exact integer identities. -/
namespace Sic4.Anchor.Replay.Linear

set_option Elab.async false
set_option maxHeartbeats 150000000
set_option maxRecDepth 32768

private theorem cert0 : Span test 11218 11224 := by decide +kernel
private theorem cert1 : Span test 11224 11228 := by decide +kernel
private theorem cert2 : Span test 11228 11232 := by decide +kernel
private theorem cert3 : Span test 11232 11233 := by decide +kernel
private theorem cert4 : Span test 11233 11239 := by decide +kernel
private theorem cert5 : Span test 11239 11244 := by decide +kernel
private theorem cert6 : Span test 11244 11247 := by decide +kernel
private theorem cert7 : Span test 11247 11252 := by decide +kernel
private theorem cert8 : Span test 11252 11256 := by decide +kernel
private theorem cert9 : Span test 11256 11262 := by decide +kernel
private theorem cert10 : Span test 11262 11269 := by decide +kernel
private theorem cert11 : Span test 11269 11280 := by decide +kernel
private theorem cert12 : Span test 11280 11291 := by decide +kernel
private theorem cert13 : Span test 11291 11294 := by decide +kernel
private theorem cert14 : Span test 11294 11295 := by decide +kernel
private theorem cert15 : Span test 11295 11297 := by decide +kernel
private theorem cert16 : Span test 11297 11303 := by decide +kernel
private theorem cert17 : Span test 11303 11307 := by decide +kernel
private theorem cert18 : Span test 11307 11309 := by decide +kernel
private theorem cert19 : Span test 11309 11310 := by decide +kernel
private theorem cert20 : Span test 11310 11313 := by decide +kernel
private theorem cert21 : Span test 11313 11314 := by decide +kernel
private theorem cert22 : Span test 11314 11320 := by decide +kernel
private theorem cert23 : Span test 11320 11322 := by decide +kernel
private theorem cert24 : Span test 11322 11327 := by decide +kernel
private theorem cert25 : Span test 11327 11333 := by decide +kernel
private theorem cert26 : Span test 11333 11338 := by decide +kernel
private theorem cert27 : Span test 11338 11343 := by decide +kernel
private theorem cert28 : Span test 11343 11344 := by decide +kernel
private theorem cert29 : Span test 11344 11347 := by decide +kernel
private theorem cert30 : Span test 11347 11350 := by decide +kernel
private theorem cert31 : Span test 11350 11351 := by decide +kernel
private theorem cert32 : Span test 11351 11352 := by decide +kernel
private theorem cert33 : Span test 11352 11355 := by decide +kernel
private theorem cert34 : Span test 11355 11361 := by decide +kernel
private theorem cert35 : Span test 11361 11363 := by decide +kernel
private theorem cert36 : Span test 11363 11366 := by decide +kernel
private theorem cert37 : Span test 11366 11372 := by decide +kernel
private theorem cert38 : Span test 11372 11376 := by decide +kernel
private theorem cert39 : Span test 11376 11379 := by decide +kernel
private theorem cert40 : Span test 11379 11382 := by decide +kernel
private theorem cert41 : Span test 11382 11387 := by decide +kernel
private theorem cert42 : Span test 11387 11396 := by decide +kernel
private theorem cert43 : Span test 11396 11401 := by decide +kernel
private theorem cert44 : Span test 11401 11403 := by decide +kernel
private theorem cert45 : Span test 11403 11407 := by decide +kernel
private theorem cert46 : Span test 11407 11412 := by decide +kernel
private theorem cert47 : Span test 11412 11416 := by decide +kernel
private theorem cert48 : Span test 11416 11419 := by decide +kernel
private theorem cert49 : Span test 11419 11423 := by decide +kernel
private theorem cert50 : Span test 11423 11428 := by decide +kernel
private theorem cert51 : Span test 11428 11429 := by decide +kernel
private theorem cert52 : Span test 11429 11432 := by decide +kernel
private theorem cert53 : Span test 11432 11435 := by decide +kernel
private theorem cert54 : Span test 11435 11438 := by decide +kernel
private theorem cert55 : Span test 11438 11439 := by decide +kernel
private theorem cert56 : Span test 11439 11443 := by decide +kernel
private theorem cert57 : Span test 11443 11446 := by decide +kernel
private theorem cert58 : Span test 11446 11449 := by decide +kernel
private theorem cert59 : Span test 11449 11451 := by decide +kernel
private theorem cert60 : Span test 11451 11452 := by decide +kernel
private theorem cert61 : Span test 11452 11453 := by decide +kernel
private theorem cert62 : Span test 11453 11455 := by decide +kernel
private theorem cert63 : Span test 11455 11456 := by decide +kernel
private theorem cert64 : Span test 11456 11459 := by decide +kernel
private theorem cert65 : Span test 11459 11461 := by decide +kernel
private theorem cert66 : Span test 11461 11463 := by decide +kernel
private theorem cert67 : Span test 11463 11465 := by decide +kernel
private theorem cert68 : Span test 11465 11467 := by decide +kernel
private theorem cert69 : Span test 11467 11468 := by decide +kernel
private theorem cert70 : Span test 11468 11471 := by decide +kernel
private theorem cert71 : Span test 11471 11477 := by decide +kernel
private theorem cert72 : Span test 11477 11484 := by decide +kernel
private theorem cert73 : Span test 11484 11488 := by decide +kernel
private theorem cert74 : Span test 11488 11490 := by decide +kernel
private theorem cert75 : Span test 11490 11492 := by decide +kernel
private theorem cert76 : Span test 11492 11495 := by decide +kernel
private theorem cert77 : Span test 11495 11497 := by decide +kernel
private theorem cert78 : Span test 11497 11499 := by decide +kernel
private theorem cert79 : Span test 11499 11501 := by decide +kernel
private theorem cert80 : Span test 11501 11503 := by decide +kernel
private theorem cert81 : Span test 11503 11506 := by decide +kernel
private theorem cert82 : Span test 11506 11509 := by decide +kernel
private theorem cert83 : Span test 11509 11514 := by decide +kernel
private theorem cert84 : Span test 11514 11521 := by decide +kernel
private theorem cert85 : Span test 11521 11525 := by decide +kernel
private theorem cert86 : Span test 11525 11527 := by decide +kernel
private theorem cert87 : Span test 11527 11529 := by decide +kernel
private theorem cert88 : Span test 11529 11530 := by decide +kernel
private theorem cert89 : Span test 11530 11531 := by decide +kernel
private theorem cert90 : Span test 11531 11532 := by decide +kernel
private theorem cert91 : Span test 11532 11535 := by decide +kernel
private theorem cert92 : Span test 11535 11536 := by decide +kernel
private theorem cert93 : Span test 11536 11538 := by decide +kernel
private theorem cert94 : Span test 11538 11539 := by decide +kernel
private theorem cert95 : Span test 11539 11544 := by decide +kernel
private theorem cert96 : Span test 11544 11546 := by decide +kernel
private theorem cert97 : Span test 11546 11548 := by decide +kernel
private theorem cert98 : Span test 11548 11550 := by decide +kernel
private theorem cert99 : Span test 11550 11551 := by decide +kernel
private theorem cert100 : Span test 11551 11552 := by decide +kernel
private theorem cert101 : Span test 11552 11553 := by decide +kernel
private theorem cert102 : Span test 11553 11554 := by decide +kernel
private theorem cert103 : Span test 11554 11560 := by decide +kernel
private theorem cert104 : Span test 11560 11561 := by decide +kernel
private theorem cert105 : Span test 11561 11562 := by decide +kernel
private theorem cert106 : Span test 11562 11564 := by decide +kernel
private theorem cert107 : Span test 11564 11566 := by decide +kernel
private theorem cert108 : Span test 11566 11569 := by decide +kernel
private theorem cert109 : Span test 11569 11570 := by decide +kernel
private theorem cert110 : Span test 11570 11571 := by decide +kernel
private theorem cert111 : Span test 11571 11572 := by decide +kernel
private theorem cert112 : Span test 11572 11574 := by decide +kernel
private theorem cert113 : Span test 11574 11579 := by decide +kernel
private theorem cert114 : Span test 11579 11582 := by decide +kernel
private theorem cert115 : Span test 11582 11584 := by decide +kernel
private theorem cert116 : Span test 11584 11586 := by decide +kernel
private theorem cert117 : Span test 11586 11591 := by decide +kernel
private theorem cert118 : Span test 11591 11592 := by decide +kernel
private theorem cert119 : Span test 11592 11593 := by decide +kernel
private theorem cert120 : Span test 11593 11594 := by decide +kernel
private theorem cert121 : Span test 11594 11595 := by decide +kernel
private theorem cert122 : Span test 11595 11596 := by decide +kernel

theorem Pass9 : Holds test 11218 11596 :=
  (Holds.concat (Holds.concat (Holds.concat (Holds.concat (Holds.concat (Holds.concat (Span.holds cert0) (Holds.concat (Span.holds cert1) (Span.holds cert2))) (Holds.concat (Holds.concat (Span.holds cert3) (Span.holds cert4)) (Holds.concat (Span.holds cert5) (Span.holds cert6)))) (Holds.concat (Holds.concat (Holds.concat (Span.holds cert7) (Span.holds cert8)) (Holds.concat (Span.holds cert9) (Span.holds cert10))) (Holds.concat (Holds.concat (Span.holds cert11) (Span.holds cert12)) (Holds.concat (Span.holds cert13) (Span.holds cert14))))) (Holds.concat (Holds.concat (Holds.concat (Span.holds cert15) (Holds.concat (Span.holds cert16) (Span.holds cert17))) (Holds.concat (Holds.concat (Span.holds cert18) (Span.holds cert19)) (Holds.concat (Span.holds cert20) (Span.holds cert21)))) (Holds.concat (Holds.concat (Holds.concat (Span.holds cert22) (Span.holds cert23)) (Holds.concat (Span.holds cert24) (Span.holds cert25))) (Holds.concat (Holds.concat (Span.holds cert26) (Span.holds cert27)) (Holds.concat (Span.holds cert28) (Span.holds cert29)))))) (Holds.concat (Holds.concat (Holds.concat (Holds.concat (Span.holds cert30) (Holds.concat (Span.holds cert31) (Span.holds cert32))) (Holds.concat (Holds.concat (Span.holds cert33) (Span.holds cert34)) (Holds.concat (Span.holds cert35) (Span.holds cert36)))) (Holds.concat (Holds.concat (Holds.concat (Span.holds cert37) (Span.holds cert38)) (Holds.concat (Span.holds cert39) (Span.holds cert40))) (Holds.concat (Holds.concat (Span.holds cert41) (Span.holds cert42)) (Holds.concat (Span.holds cert43) (Span.holds cert44))))) (Holds.concat (Holds.concat (Holds.concat (Holds.concat (Span.holds cert45) (Span.holds cert46)) (Holds.concat (Span.holds cert47) (Span.holds cert48))) (Holds.concat (Holds.concat (Span.holds cert49) (Span.holds cert50)) (Holds.concat (Span.holds cert51) (Span.holds cert52)))) (Holds.concat (Holds.concat (Holds.concat (Span.holds cert53) (Span.holds cert54)) (Holds.concat (Span.holds cert55) (Span.holds cert56))) (Holds.concat (Holds.concat (Span.holds cert57) (Span.holds cert58)) (Holds.concat (Span.holds cert59) (Span.holds cert60))))))) (Holds.concat (Holds.concat (Holds.concat (Holds.concat (Holds.concat (Span.holds cert61) (Holds.concat (Span.holds cert62) (Span.holds cert63))) (Holds.concat (Holds.concat (Span.holds cert64) (Span.holds cert65)) (Holds.concat (Span.holds cert66) (Span.holds cert67)))) (Holds.concat (Holds.concat (Holds.concat (Span.holds cert68) (Span.holds cert69)) (Holds.concat (Span.holds cert70) (Span.holds cert71))) (Holds.concat (Holds.concat (Span.holds cert72) (Span.holds cert73)) (Holds.concat (Span.holds cert74) (Span.holds cert75))))) (Holds.concat (Holds.concat (Holds.concat (Holds.concat (Span.holds cert76) (Span.holds cert77)) (Holds.concat (Span.holds cert78) (Span.holds cert79))) (Holds.concat (Holds.concat (Span.holds cert80) (Span.holds cert81)) (Holds.concat (Span.holds cert82) (Span.holds cert83)))) (Holds.concat (Holds.concat (Holds.concat (Span.holds cert84) (Span.holds cert85)) (Holds.concat (Span.holds cert86) (Span.holds cert87))) (Holds.concat (Holds.concat (Span.holds cert88) (Span.holds cert89)) (Holds.concat (Span.holds cert90) (Span.holds cert91)))))) (Holds.concat (Holds.concat (Holds.concat (Holds.concat (Span.holds cert92) (Holds.concat (Span.holds cert93) (Span.holds cert94))) (Holds.concat (Holds.concat (Span.holds cert95) (Span.holds cert96)) (Holds.concat (Span.holds cert97) (Span.holds cert98)))) (Holds.concat (Holds.concat (Holds.concat (Span.holds cert99) (Span.holds cert100)) (Holds.concat (Span.holds cert101) (Span.holds cert102))) (Holds.concat (Holds.concat (Span.holds cert103) (Span.holds cert104)) (Holds.concat (Span.holds cert105) (Span.holds cert106))))) (Holds.concat (Holds.concat (Holds.concat (Holds.concat (Span.holds cert107) (Span.holds cert108)) (Holds.concat (Span.holds cert109) (Span.holds cert110))) (Holds.concat (Holds.concat (Span.holds cert111) (Span.holds cert112)) (Holds.concat (Span.holds cert113) (Span.holds cert114)))) (Holds.concat (Holds.concat (Holds.concat (Span.holds cert115) (Span.holds cert116)) (Holds.concat (Span.holds cert117) (Span.holds cert118))) (Holds.concat (Holds.concat (Span.holds cert119) (Span.holds cert120)) (Holds.concat (Span.holds cert121) (Span.holds cert122))))))))

end Sic4.Anchor.Replay.Linear

import Sic4.ReplayGraphMaps

/-! All 5,040 label inverses agree with the permutation enumeration. -/
namespace Sic4.Anchor.Replay.GraphTrace
open Elim Slots

set_option maxHeartbeats 60000000
set_option maxRecDepth 8192
set_option Elab.async false

#time private theorem inverse1 : MapRange 128 256 := mapVerified (by decide +kernel)
#time private theorem inverse2 : MapRange 384 256 := mapVerified (by decide +kernel)
#time private theorem inverse3 : MapRange 640 256 := mapVerified (by decide +kernel)
#time private theorem inverse4 : MapRange 896 256 := mapVerified (by decide +kernel)
#time private theorem inverse5 : MapRange 1152 256 := mapVerified (by decide +kernel)
#time private theorem inverse6 : MapRange 1408 256 := mapVerified (by decide +kernel)
#time private theorem inverse7 : MapRange 1664 256 := mapVerified (by decide +kernel)
#time private theorem inverse8 : MapRange 1920 256 := mapVerified (by decide +kernel)
#time private theorem inverse9 : MapRange 2176 256 := mapVerified (by decide +kernel)
#time private theorem inverse10 : MapRange 2432 256 := mapVerified (by decide +kernel)
#time private theorem inverse11 : MapRange 2688 256 := mapVerified (by decide +kernel)
#time private theorem inverse12 : MapRange 2944 256 := mapVerified (by decide +kernel)
#time private theorem inverse13 : MapRange 3200 256 := mapVerified (by decide +kernel)
#time private theorem inverse14 : MapRange 3456 256 := mapVerified (by decide +kernel)
#time private theorem inverse15 : MapRange 3712 256 := mapVerified (by decide +kernel)
#time private theorem inverse16 : MapRange 3968 256 := mapVerified (by decide +kernel)
#time private theorem inverse17 : MapRange 4224 256 := mapVerified (by decide +kernel)
#time private theorem inverse18 : MapRange 4480 256 := mapVerified (by decide +kernel)
#time private theorem inverse19 : MapRange 4736 256 := mapVerified (by decide +kernel)
#time private theorem inverse20 : MapRange 4992 48 := mapVerified (by decide +kernel)

theorem maps_verified : MapRange 0 5040 :=
  ((((((((((((((((((((inverse0.append inverse1).append inverse2).append inverse3).append inverse4).append inverse5).append inverse6).append inverse7).append inverse8).append inverse9).append inverse10).append inverse11).append inverse12).append inverse13).append inverse14).append inverse15).append inverse16).append inverse17).append inverse18).append inverse19).append inverse20)

theorem inverse_eq (k : ℕ) :
    inverse (k % 5040) = positions (movement 7 k).symm := by
  rw [maps_verified _ (Nat.zero_le _) (Nat.mod_lt k (by decide))]
  congr 2
  unfold movement
  congr 1
  apply Fin.ext
  exact Nat.mod_mod _ _

end Sic4.Anchor.Replay.GraphTrace

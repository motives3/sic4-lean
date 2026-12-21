import Sic4.AnchorBlocks
import Sic4.AnchorRecovery
import Sic4.AnchorErrorsCertificate
import Sic4.Equiangular

/-! A single finite certificate suffices for all configurations.
The certificate type mentions the reference frame and the diagrams only.
No hypothesis about the unknown frame occurs in its data. -/
noncomputable section
namespace Sic4.Anchor.Data

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

abbrev Witness := Elim.Certificate (tables standard) Auxiliaries query

theorem all_grams (w : Witness) (S : SIC) :
    ∀ b, realGram (tables S b) = realGram (tables standard b) :=
  w.gram_eq S (tables S) (identity S)

theorem classification (w : Witness) (S : SIC) : S.IsStandard :=
  standard_of_grams S (all_grams w S 0) (all_grams w S 1)

theorem sixteen (w : Witness) (v : Fin 16 → Fin 4 → ℂ) (c : ℝ)
    (unit : ∀ i, overlap (v i) (v i) = 1)
    (ang : ∀ i j, i ≠ j → Complex.normSq (overlap (v i) (v j)) = c)
    (dist : ∀ i j, i ≠ j → ∀ z : ℂ, v j ≠ z • v i) :
    c = 1/5 ∧ ∃ (σ : Equiv.Perm Label) (U : Mat), U.conjTranspose * U = 1 ∧
      ∀ i, ∃ z : ℂ, Complex.normSq z = 1 ∧ U.mulVec (v i) = z • standard.v (σ i) := by
  have hc := distinct_angle v c unit ang dist
  exact ⟨hc, classification w ⟨v,unit,fun i j e => (ang i j e).trans hc⟩⟩

end Sic4.Anchor.Data

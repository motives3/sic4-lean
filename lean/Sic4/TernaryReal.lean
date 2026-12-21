import Sic4.TernaryPhysicalSign
import Sic4.TernaryModelLiftShape

/-! Realizing the positive choice of the square root. -/
noncomputable section
namespace Sic4.Walsh
open Complex Matrix IsLocalRing FourierTail SIC

private theorem physical_ray {z w : ℂ} (real : star z = z) (imag : star w = -w)
    (u : Label) : star (modelRay z w u) = modelRay z (-w) u := by
  have seed (a k : Fin 4) : star (modelSeed z w a k) = modelSeed z (-w) a k := by
    fin_cases a <;> fin_cases k <;> simp [modelSeed,real,imag]
  have sign (b) : star (modelSign ℂ b) = modelSign ℂ b := by
    unfold modelSign
    split <;> simp
  funext k
  fin_cases k <;> simp [modelRay,seed,sign,mul_comm]

/-- Every positive algebraic model admits a physical realization in the
specified order. No choice of signs for the two parameters is needed. -/
theorem physical_model {z w : ℂ} (hz : z^2-2 = (Real.sqrt 5 : ℂ)) (hw : w^2 = -1) :
    ∃ S : SIC, ∀ u v, overlap (S.v u) (S.v v) = modelGram z w u v := by
  have e : z^2 = (amplitude : ℂ)^2 := by
    rw [← ofReal_pow,amplitude_eq,ofReal_add,ofReal_ofNat]
    linear_combination hz
  have real : star z = z := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp e with rfl|rfl <;> simp [Complex.star_def]
  have imag : star w = -w := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hw.trans I_sq.symm) with rfl|rfl <;>
      simp [Complex.star_def]
  have h := modelGram_mem (show (z^2-2)^2=5 by rw [hz]; exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)) hw
  let v (i) := (normalizer : ℂ) • modelRay z w i
  have eq (i k) : overlap (v i) (v k) = modelGram z w i k := by
    have n : ((normalizer ^ 2 : ℝ) : ℂ) * (z^2+3) = 1 := by rw [e]; exact_mod_cast normalizer_eq
    have nz : z^2+3 ≠ 0 := right_ne_zero_of_mul (by rw [n]; exact one_ne_zero)
    unfold v
    rw [scale_overlap,modelGram,of_apply,eq_div_iff nz,mul_right_comm,n,one_mul,overlap,
      physical_ray real imag]
  refine ⟨⟨v,fun i => (eq i i).trans (h.2.1 i),?_⟩,eq⟩
  intro i k ne
  apply ofReal_injective
  rw [Complex.normSq_eq_conj_mul_self]
  have r : star (overlap (v i) (v k)) = overlap (v k) (v i) := by
    rw [overlap,overlap,Matrix.star_dotProduct,star_star]
  rw [← Complex.star_def,r,eq,eq,h.2.2 k i ne.symm]
  norm_num

end Sic4.Walsh

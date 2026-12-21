import Sic4.Character
import Mathlib.Algebra.Star.BigOperators
import Mathlib.Data.Real.Sqrt

/-! Quadratic measurements of the remaining twelve lines. The saturation
argument only needs squares of the anchor overlaps, so it includes all
real Gram sign patterns. -/

noncomputable section
namespace Sic4.SIC
open Matrix Finset

variable (S : SIC)

/-- Tensor-square tightness in scalar form. -/
theorem square_moment (x y : Vec) :
    (∑ k, overlap x (S.v k)^2 * star (overlap y (S.v k)^2)) =
      (8/5 : ℂ) * overlap x y ^ 2 := by
  let A := vecMulVec y (star x)
  have at1 : A.trace = overlap x y := by rw [show A = vecMulVec y (star x) from rfl,
    trace_vecMulVec, dotProduct_comm, overlap]
  have aa : A * A = overlap x y • A := by
    unfold A overlap
    rw [vecMulVec_mul_vecMulVec, vecMulVec_smul]
  have term (k : Label) : (A * S.P k).trace * (A * S.P k).trace =
      overlap x (S.v k)^2 * star (overlap y (S.v k)^2) := by
    have eq : (A * S.P k).trace = overlap x (S.v k) * star (overlap y (S.v k)) := by
      unfold A P overlap
      rw [vecMulVec_mul_vecMulVec, trace_vecMulVec, dotProduct_smul, smul_eq_mul,
        dotProduct_comm y, star_dotProduct (S.v k) y]
    rw [eq, ← sq, mul_pow, star_pow]
  have h := S.second_moment A A
  simp only [term, aa, trace_smul, smul_eq_mul, at1] at h
  linear_combination h/5

theorem quartet_saturation_sq (b : Fin 4 → Label) (hb : Function.Injective b)
    (hg : ∀ i j, i ≠ j → overlap (S.v (b i)) (S.v (b j)) ^ 2 = 1/5)
    (k : Label) (hk : ∀ i, b i ≠ k) : (∑ i, overlap (S.v (b i)) (S.v k) ^ 2) = 0 := by
  let f (i : Fin 4) (l : Label) := overlap (S.v (b i)) (S.v l)^2
  let F (l : Label) := ∑ i, f i l
  have hits (j : Fin 4) : F (b j) = 8/5 := by
    have entry (i : Fin 4) : f i (b j) = 1/5 + (if i = j then 4/5 else 0) := by
      unfold f
      split
      · subst i
        rw [S.unit]
        norm_num
      · rename_i h
        rw [hg i j h, add_zero]
    unfold F
    simp only [entry, sum_add_distrib, sum_ite_eq', mem_univ, if_true, sum_const,
      card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
  have row (j : Fin 4) : (∑ l, F l * star (f j l)) = (8/5 : ℂ)^2 := by
    unfold F
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    unfold f
    simp only [S.square_moment, ← Finset.mul_sum]
    exact (congrArg ((8/5 : ℂ) * ·) (hits j)).trans (sq _).symm
  have total : (∑ l, F l * star (F l)) = 4 * (8/5 : ℂ)^2 := by
    have h (l : Label) : F l * star (F l) = ∑ j, F l * star (f j l) := by
      rw [← Finset.mul_sum, ← star_sum]
    simp only [h]
    rw [Finset.sum_comm]
    simp only [row, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  let t := univ.image b
  have known : (∑ l ∈ t, F l * star (F l)) = 4 * (8/5 : ℂ)^2 := by
    unfold t
    rw [Finset.sum_image hb.injOn]
    simp only [hits, star_div₀, star_ofNat, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_ofNat, sq]
  have rest : (∑ l ∈ univ \ t, F l * star (F l)) = 0 := by
    rw [← Finset.sum_sdiff (subset_univ t), known] at total
    exact add_right_cancel (total.trans (zero_add _).symm)
  have real : (∑ l ∈ univ \ t, Complex.normSq (F l)) = 0 := by
    apply Complex.ofReal_injective
    rw [show (Complex.ofReal : ℝ → ℂ) = Complex.ofRealHom from rfl, map_sum]
    simpa only [Complex.ofRealHom_eq_coe, Complex.star_def, Complex.mul_conj, Complex.ofReal_zero]
      using rest
  have kn : k ∈ univ \ t := by simp [t, hk]
  exact Complex.normSq_eq_zero.mp
    ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Complex.normSq_nonneg _)).mp real k kn)

theorem quartet_saturation (b : Fin 4 → Label) (hb : Function.Injective b)
    (hg : ∀ i j, i ≠ j → overlap (S.v (b i)) (S.v (b j)) = (Real.sqrt 5 : ℂ)/5)
    (k : Label) (hk : ∀ i, b i ≠ k) : (∑ i, overlap (S.v (b i)) (S.v k) ^ 2) = 0 := by
  apply S.quartet_saturation_sq b hb _ k hk
  intro i j h
  have q : (Real.sqrt 5 : ℂ)^2 = 5 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (5:ℝ) ≥ 0)
  rw [hg i j h, div_pow, q]
  norm_num

end Sic4.SIC

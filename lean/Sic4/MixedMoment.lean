import Sic4.Triple
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.FinCases

/-! A real signed quartet with a single negative edge. Its Gram kernel
gives a linear relation on every column. Tightness fixes the first moment
of the squared moduli of the normalized pair sums on the other twelve. -/

noncomputable section
namespace Sic4.SIC
open Matrix Finset

variable (S : SIC) (b : Fin 4 → Label) (hb : Function.Injective b)
    (hg : ∀ i j, i ≠ j → overlap (S.v (b i)) (S.v (b j)) =
      if i < 2 ∧ j < 2 then -(Real.sqrt 5 : ℂ)/5 else (Real.sqrt 5 : ℂ)/5)

def mixedCode (k : Label) (i : Fin 4) : ℂ :=
  overlap (S.v (b i)) (S.v k) / overlap (S.v (b 0)) (S.v k)

include hb hg in
private theorem mixed_gram (i j : Fin 4) :
    overlap (S.v (b i)) (S.v (b j)) =
      if i = j then 1 else if i < 2 ∧ j < 2 then -(Real.sqrt 5 : ℂ)/5 else
        (Real.sqrt 5 : ℂ)/5 := by
  by_cases he : b i = b j
  · rw [hb he, S.unit, if_pos rfl]
  · have hn : i ≠ j := fun h => he (congrArg b h)
    rw [hg i j hn, if_neg hn]

private theorem vanish (x : Vec) (h : overlap x x = 0) : x = 0 := by
  have hh := congrArg Complex.re h
  simp only [overlap, dotProduct, Pi.star_apply, Complex.star_def,
    ← Complex.normSq_eq_conj_mul_self, ← Complex.coe_reAddGroupHom, map_sum] at hh
  simp only [Complex.coe_reAddGroupHom, Complex.ofReal_re, Complex.zero_re] at hh
  funext i
  exact Complex.normSq_eq_zero.mp
    ((sum_eq_zero_iff_of_nonneg (fun _ _ => Complex.normSq_nonneg _)).mp hh i (mem_univ i))

private theorem starVec_add (u v : Vec) : star (u + v) = star u + star v := by
  funext j
  simp

private theorem starVec_sub (u v : Vec) : star (u - v) = star u - star v := by
  funext j
  simp

private theorem scalar_row (r : ℝ) (x y u v z : Vec) :
    overlap (x + y - (r : ℂ) • (u + v)) z =
      overlap x z + overlap y z - (r : ℂ) * (overlap u z + overlap v z) := by
  have hs : star ((r : ℂ) • (u + v)) = (r : ℂ) • star (u + v) := by
    funext j
    simp [Complex.star_def, mul_comm, mul_add]
  simp only [overlap, starVec_sub, starVec_add, hs, sub_dotProduct, add_dotProduct, smul_dotProduct,
    smul_eq_mul]

include hb hg in
theorem mixed_vectors :
    S.v (b 0) + S.v (b 1) = (((Real.sqrt 5 - 1)/2 : ℝ) : ℂ) • (S.v (b 2) + S.v (b 3)) := by
  let r := (Real.sqrt 5 - 1)/2
  let X := S.v (b 0) + S.v (b 1) - (r : ℂ) • (S.v (b 2) + S.v (b 3))
  have ortho (i : Fin 4) : overlap X (S.v (b i)) = 0 := by
    have hq : (Real.sqrt 5 : ℂ) ^ 2 = 5 := by
      exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
    dsimp only [X]
    rw [scalar_row]
    fin_cases i <;> simp +decide [S.mixed_gram b hb hg, r] <;>
      first | linear_combination -hq / 5 | linear_combination -hq / 10
  apply sub_eq_zero.mp
  apply vanish
  change overlap X X = 0
  have col (i : Fin 4) : star X ⬝ᵥ S.v (b i) = 0 := ortho i
  change star X ⬝ᵥ (S.v (b 0) + S.v (b 1) - (r : ℂ) • (S.v (b 2) + S.v (b 3))) = 0
  rw [dotProduct_sub, dotProduct_add, dotProduct_smul, dotProduct_add, col, col, col, col]
  simp

include hb hg in
theorem mixed_relation (k : Label) :
    1 + S.mixedCode b k 1 =
      (((Real.sqrt 5 - 1)/2 : ℝ) : ℂ) * (S.mixedCode b k 2 + S.mixedCode b k 3) := by
  have row := scalar_row ((Real.sqrt 5 - 1)/2) (S.v (b 0)) (S.v (b 1)) (S.v (b 2))
    (S.v (b 3)) (S.v k)
  rw [S.mixed_vectors b hb hg, sub_self, overlap, show star (0 : Vec) = 0 by funext l; simp, zero_dotProduct] at row
  have he := sub_eq_zero.mp row.symm
  unfold mixedCode
  rw [← add_div, ← mul_div_assoc, ← he, add_div, div_self (S.overlap_nonzero _ _)]

theorem normSq_sum (x : Vec) :
    (∑ k, (Complex.normSq (overlap x (S.v k)) : ℂ)) = 4 * overlap x x := by
  let A := vecMulVec x (star x)
  have he (k : Label) : (A * S.P k).trace = (Complex.normSq (overlap x (S.v k)) : ℂ) := by
    unfold A P overlap
    rw [vecMulVec_mul_vecMulVec, trace_vecMulVec, dotProduct_smul, smul_eq_mul,
      dotProduct_comm x, Matrix.star_dotProduct (S.v k) x, Complex.star_def, Complex.mul_conj]
  have h := S.sum_tr A
  simp only [he] at h
  rw [h, show A.trace = overlap x x by rw [show A = vecMulVec x (star x) from rfl,
    trace_vecMulVec, dotProduct_comm]; rfl]

include hb hg in
theorem mixed_sum :
    (∑ k ∈ (univ.image b)ᶜ, Complex.normSq (1 + S.mixedCode b k 1)) =
      10 * (4 * ((Real.sqrt 5 - 1)/2) ^ 2 / (1 + ((Real.sqrt 5 - 1)/2) ^ 2)) := by
  let q := Real.sqrt 5
  let x := S.v (b 0) + S.v (b 1)
  let F (k : Label) := Complex.normSq (overlap x (S.v k))
  have row (k : Label) : overlap x (S.v k) =
      overlap (S.v (b 0)) (S.v k) + overlap (S.v (b 1)) (S.v k) := by
    simp only [x, overlap, starVec_add, add_dotProduct]
  have total : (∑ k, F k) = 4 * (2 - 2*q/5) := by
    apply Complex.ofReal_injective
    rw [show (Complex.ofReal : ℝ → ℂ) = Complex.ofRealHom from rfl, map_sum]
    simp only [F, Complex.ofRealHom_eq_coe, normSq_sum]
    have hn : overlap x x = overlap x (S.v (b 0)) + overlap x (S.v (b 1)) :=
      dotProduct_add _ _ _
    rw [hn, row, row]
    simp +decide [S.mixed_gram b hb hg, q]
    ring
  have part (i : Fin 4) : F (b i) =
      if i < 2 then (1 - q/5)^2 else (2*q/5)^2 := by
    have h : overlap x (S.v (b i)) = ((if i < 2 then 1 - q/5 else 2*q/5 : ℝ) : ℂ) := by
      rw [row]
      fin_cases i <;> simp +decide [S.mixed_gram b hb hg, q] <;> ring
    unfold F
    rw [h, Complex.normSq_ofReal, ← sq]
    split <;> rfl
  have known : (∑ k ∈ univ.image b, F k) = 2 * (1 - q/5)^2 + 2 * (2*q/5)^2 := by
    rw [sum_image hb.injOn, Fin.sum_univ_four]
    simp +decide [part]
    ring
  have outside (k : Label) (hk : k ∈ (univ.image b)ᶜ) :
      Complex.normSq (1 + S.mixedCode b k 1) = 5 * F k := by
    have hne : b 0 ≠ k := fun h => (mem_compl.mp hk) (mem_image.mpr ⟨0, mem_univ _, h⟩)
    have h : 1 + S.mixedCode b k 1 =
        overlap x (S.v k) / overlap (S.v (b 0)) (S.v k) := by
      rw [row, add_div, div_self (S.overlap_nonzero _ _), mixedCode]
    rw [h, Complex.normSq_div, S.angle _ _ hne]
    unfold F
    ring
  have partSum := sum_add_sum_compl (univ.image b) F
  rw [total, known] at partSum
  rw [sum_congr rfl outside, ← Finset.mul_sum]
  have hq : q ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  rw [← mul_div_assoc, eq_div_iff (by positivity)]
  change 5 * (∑ k ∈ (univ.image b)ᶜ, F k) * (1 + ((q - 1) / 2) ^ 2) =
    10 * (4 * ((q - 1) / 2) ^ 2)
  linear_combination 5 * (1 + ((q-1)/2)^2) * partSum - (q^2/2 + 11/2) * hq

end Sic4.SIC

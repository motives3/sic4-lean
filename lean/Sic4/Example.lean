import Sic4.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Data.Real.Sqrt

/-! A concrete sixteen-line SIC. The four Walsh orbits are written in the
coordinates of the archived Bengtsson array, allowing column signs and
permutations within each orbit. -/

noncomputable section
namespace Sic4.Walsh
open Complex Matrix
open scoped Matrix

abbrev Bits := Fin 2 × Fin 2
abbrev Index := Fin 4 × Bits

def decode : Label ≃ Index :=
  (finProdFinEquiv (m := 4) (n := 4)).symm.trans
    (Equiv.prodCongr (Equiv.refl _) (finProdFinEquiv (m := 2) (n := 2)).symm)

def sgn (u : Fin 2) : ℝ := if u = 0 then 1 else -1

theorem signs (u v : Fin 2) : sgn u * sgn v = if u = v then 1 else -1 := by
  fin_cases u <;> fin_cases v <;> norm_num [sgn]

def seed (x : ℝ) (i : Fin 4) : Vec :=
  ![![ (x : ℂ), 1, 1, 1], ![I, (x : ℂ), 1, -I],
    ![I, I, (x : ℂ), -1], ![I, 1, -I, (x : ℂ)]] i

def masked (v : Vec) (p : Bits) : Vec :=
  ![v 0, sgn p.1 * v 1, sgn p.2 * v 2, (sgn p.1 * sgn p.2 : ℝ) * v 3]

def walsh (v w : Vec) (a b : ℝ) : ℂ :=
  star (v 0) * w 0 + a * star (v 1) * w 1 +
    b * star (v 2) * w 2 + (a * b : ℝ) * star (v 3) * w 3

theorem masked_overlap (v w : Vec) (p q : Bits) :
    overlap (masked v p) (masked w q) =
      walsh v w (sgn p.1 * sgn q.1) (sgn p.2 * sgn q.2) := by
  simp [overlap, dotProduct, Fin.sum_univ_succ, masked, walsh, Complex.star_def]
  ring

def weight (i : Fin 4) (a b : ℝ) : ℝ := ![1, a, b, a*b] i

set_option maxHeartbeats 800000 in
theorem same_seed (x : ℝ) (i : Fin 4) (a b : ℝ) :
    walsh (seed x i) (seed x i) a b =
      (((1+a)*(1+b) + (x^2-1) * weight i a b : ℝ) : ℂ) := by
  fin_cases i <;> apply Complex.ext <;>
    simp [walsh, seed, weight, Complex.star_def, sq] <;> ring

set_option maxHeartbeats 2000000 in
theorem different_seeds (x : ℝ) (i j : Fin 4) (h : i ≠ j) (a b : ℝ)
    (ha : a^2 = 1) (hb : b^2 = 1) :
    normSq (walsh (seed x i) (seed x j) a b) = 2*x^2+2 := by
  fin_cases i <;> fin_cases j <;> try exact (h rfl).elim
  all_goals
    simp [walsh, seed, Complex.star_def, normSq_apply]
    ring_nf
    simp only [ha, hb]
    ring

theorem weight_sq (i : Fin 4) (a b : ℝ) (ha : a^2 = 1) (hb : b^2 = 1) :
    (weight i a b)^2 = 1 := by
  fin_cases i <;> simp [weight, mul_pow, ha, hb]

theorem sign_pair_sq (u v : Fin 2) : (sgn u * sgn v)^2 = 1 := by
  rw [signs]
  split <;> norm_num

def raw (x : ℝ) (u : Index) : Vec := masked (seed x u.1) u.2

theorem raw_unit (x : ℝ) (u : Index) :
    overlap (raw x u) (raw x u) = ((x^2 + 3 : ℝ) : ℂ) := by
  rw [raw, masked_overlap, signs, signs, if_pos rfl, if_pos rfl, same_seed]
  have hw : weight u.1 1 1 = 1 := by
    generalize u.1 = i
    fin_cases i <;> norm_num [weight]
  rw [hw]
  congr 1
  ring

theorem raw_cross (x : ℝ) (hx : (x^2 - 2)^2 = 5) (u v : Index) (hne : u ≠ v) :
    normSq (overlap (raw x u) (raw x v)) = (x^2 + 3)^2 / 5 := by
  rw [raw, raw, masked_overlap]
  have ha := sign_pair_sq u.2.1 v.2.1
  have hb := sign_pair_sq u.2.2 v.2.2
  by_cases he : u.1 = v.1
  · have hh : (1 + sgn u.2.1 * sgn v.2.1) * (1 + sgn u.2.2 * sgn v.2.2) = 0 := by
      rw [signs, signs]
      split
      · rename_i h
        have h' : u.2.2 ≠ v.2.2 := fun hh => hne (Prod.ext he (Prod.ext h hh))
        rw [if_neg h']
        ring
      · ring
    rw [he, same_seed, hh, zero_add, normSq_ofReal, ← sq, mul_pow, weight_sq _ _ _ ha hb]
    linear_combination 4 / 5 * hx
  · rw [different_seeds _ _ _ he _ _ ha hb]
    linear_combination -1 / 5 * hx

theorem scale_overlap (y : ℝ) (v w : Vec) :
    overlap ((y : ℂ) • v) ((y : ℂ) • w) = ((y^2 : ℝ) : ℂ) * overlap v w := by
  have hs : star ((y : ℂ) • v) = (y : ℂ) • star v := by
    funext j
    simp [Complex.star_def, mul_comm]
  rw [overlap, hs, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    overlap, ofReal_pow, sq, mul_assoc]

def build (x y : ℝ) (hx : (x^2 - 2)^2 = 5) (hy : y^2 * (x^2 + 3) = 1) : SIC where
  v i := (y : ℂ) • raw x (decode i)
  unit i := by
    rw [scale_overlap, raw_unit, ← ofReal_mul, hy, ofReal_one]
  angle i j h := by
    rw [scale_overlap, normSq_mul, normSq_ofReal, raw_cross x hx _ _ (decode.injective.ne h)]
    calc
      _ = (y^2 * (x^2 + 3))^2 / 5 := by ring
      _ = _ := by rw [hy, one_pow]

def amplitude : ℝ := Real.sqrt (2 + Real.sqrt 5)

theorem amplitude_eq : amplitude ^ 2 = 2 + Real.sqrt 5 := by
  apply Real.sq_sqrt
  exact add_nonneg (by norm_num) (Real.sqrt_nonneg _)

theorem amplitude_poly : (amplitude ^ 2 - 2)^2 = 5 := by
  rw [amplitude_eq, add_sub_cancel_left, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]

def normalizer : ℝ := (Real.sqrt (amplitude ^ 2 + 3))⁻¹

theorem normalizer_eq : normalizer ^ 2 * (amplitude ^ 2 + 3) = 1 := by
  have hp : 0 < amplitude ^ 2 + 3 := add_pos_of_nonneg_of_pos (sq_nonneg _) (by norm_num)
  rw [normalizer, inv_pow, Real.sq_sqrt hp.le, inv_mul_cancel₀ hp.ne']

end Sic4.Walsh

namespace Sic4

/-- A fixed reference orbit constructed from four explicit Walsh seeds. -/
def standard : SIC :=
  Walsh.build Walsh.amplitude Walsh.normalizer Walsh.amplitude_poly Walsh.normalizer_eq

theorem sic_nonempty : Nonempty SIC := ⟨standard⟩

end Sic4

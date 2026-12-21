import Sic4.AnchorCorrectionRows
import Sic4.LinkWalsh

/-! The three dyadic constants below have errors at most one unit in the
last place. We check them directly using a tighter rational enclosure of
the positive square root of five. -/
noncomputable section
namespace Sic4.Anchor.Correction
open Finset Matrix Link.WalshCheck

set_option maxHeartbeats 1300000

def q160 : ℤ := 3268017010299143227514232225535467587575522545367
def t160 : ℤ := 3008020326264312366364801663359027423801323305699
def qt160 : ℤ := 6726137927228098486009689105143779533420121975760

private def q200 : ℝ := 3593222702593667926782339784505377120436450627191250270594032

private theorem q_bounds :
    q200 / 2^200 ≤ Real.sqrt 5 ∧ Real.sqrt 5 ≤ (q200 + 1) / 2^200 := by
  constructor
  · rw [Real.le_sqrt (by unfold q200; positivity) (by norm_num)]
    norm_num [q200]
  · rw [Real.sqrt_le_iff]
    norm_num [q200]

theorem q_error : |Real.sqrt 5 - (q160 : ℝ) / 2^160| ≤ 1 / 2^160 := by
  have ⟨hl,hu⟩ := q_bounds
  unfold q200 at hl hu
  rw [abs_le]
  norm_num [q160]
  constructor <;> linarith only [hl,hu]

theorem t_error : |Walsh.amplitude - (t160 : ℝ) / 2^160| ≤ 1 / 2^160 := by
  have ⟨hl,hu⟩ := q_bounds
  unfold q200 at hl hu
  have a : 0 ≤ Walsh.amplitude := Real.sqrt_nonneg _
  rw [abs_le, le_sub_iff_add_le, sub_le_iff_le_add]
  constructor
  · apply le_of_sq_le_sq _ a
    rw [Walsh.amplitude_eq]
    norm_num [t160]
    linarith only [hl]
  · apply le_of_sq_le_sq _ (by norm_num [t160])
    rw [Walsh.amplitude_eq]
    norm_num [t160]
    linarith only [hu]

theorem qt_error :
    |Real.sqrt 5 * Walsh.amplitude - (qt160 : ℝ) / 2^160| ≤ 1 / 2^160 := by
  have ⟨hl,hu⟩ := q_bounds
  unfold q200 at hl hu
  have a : 0 ≤ Walsh.amplitude := Real.sqrt_nonneg _
  have s : (Real.sqrt 5 * Walsh.amplitude) ^ 2 = 5 * (2 + Real.sqrt 5) := by
    rw [mul_pow, Walsh.amplitude_eq, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
  rw [abs_le, le_sub_iff_add_le, sub_le_iff_le_add]
  constructor
  · apply le_of_sq_le_sq _ (by positivity)
    rw [s]
    norm_num [qt160]
    linarith only [hl]
  · apply le_of_sq_le_sq _ (by norm_num [qt160])
    rw [s]
    norm_num [qt160]
    linarith only [hu]

def truncate160 (z : R) : ℤ :=
  z.1.1 * 2^160 + z.1.2 * q160 + z.2.1 * t160 + z.2.2 * qt160

/-- Only three coordinates need bounds since the constant term is exact. -/
def bounded (z : R) : Prop :=
  |z.1.2| ≤ 2^63 ∧ |z.2.1| ≤ 2^63 ∧ |z.2.2| ≤ 2^63

theorem truncation_error (z : R) (h : bounded z) :
    |evalR z - (truncate160 z : ℝ) / 2^160| ≤ 3 * (2^63 * (1 / 2^160)) := by
  have b (x : ℤ) (hx : |x| ≤ 2^63) (y : ℝ) (hy : |y| ≤ 1 / 2^160) :
      |(x : ℝ) * y| ≤ 2^63 * (1 / 2^160) := by
    rw [abs_mul]
    exact mul_le_mul (by exact_mod_cast hx) hy (abs_nonneg _) (by positivity)
  have e : evalR z - (truncate160 z : ℝ) / 2^160 =
      z.1.2 * (Real.sqrt 5 - (q160 : ℝ) / 2^160) +
      z.2.1 * (Walsh.amplitude - (t160 : ℝ) / 2^160) +
      z.2.2 * (Real.sqrt 5 * Walsh.amplitude - (qt160 : ℝ) / 2^160) := by
    unfold evalR evalQ truncate160
    push_cast
    ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  refine (add_le_add (abs_add_le _ _) (b _ h.2.2 _ qt_error)).trans ?_
  linarith only [b _ h.1 _ q_error, b _ h.2.1 _ t_error]

variable {I J L P T : Type*}

def truncatedRows (c : T → I → R) (d : I → ℤ) : Matrix T I ℝ :=
  Matrix.of fun r i => (truncate160 (c r i) : ℝ) * (d i : ℝ) / (2^160 * 4^11)

private theorem entry_error (z : R) (d : ℤ)
    (hz : bounded z) (hd : |d| ≤ 2^16) :
    |evalR z / 4^11 * (d : ℝ) - (truncate160 z : ℝ) * (d : ℝ) / (2^160 * 4^11)| ≤
      1 / 2^90 := by
  have b : |(d : ℝ)| ≤ 2^16 := by exact_mod_cast hd
  rw [show evalR z / 4^11 * (d : ℝ) - (truncate160 z : ℝ) * (d : ℝ) / (2^160 * 4^11) =
    (evalR z - (truncate160 z : ℝ) / 2^160) * d / 4^11 by ring,
    abs_div, abs_mul, abs_of_pos (by positivity : 0 < (4 : ℝ)^11)]
  exact (div_le_div_of_nonneg_right
    (mul_le_mul (truncation_error z hz) b (abs_nonneg _) (by positivity))
    (by positivity : 0 ≤ (4 : ℝ)^11)).trans (by norm_num)

variable [Fintype I] [DecidableEq I] [Fintype T]

/-- At most 2^20 entries suffice for the bound used in the kernel correction. -/
theorem truncation_sq (V : Matrix I L ℂ) (row : T → L ⊕ L) (c : T → I → R)
    (d : I → ℤ) (hsize : Fintype.card T * Fintype.card I ≤ 2^20)
    (hc : ∀ r i, parts V (row r) i = evalR (c r i) / 4^11)
    (hb : ∀ r i, bounded (c r i)) (hd : ∀ i, |d i| ≤ 2^16) :
    sq ((scaled V (fun i => (d i : ℝ))).submatrix row id - truncatedRows c d) ≤
      1 / 2^160 := by
  calc
    _ ≤ ∑ _r : T, ∑ _i : I, (1 / (2 : ℝ)^90)^2 := by
      refine sum_le_sum fun r _ => sum_le_sum fun i _ => ?_
      simp only [Matrix.sub_apply, scaled, Matrix.submatrix_apply, Matrix.mul_diagonal,
        truncatedRows, Matrix.of_apply, id_eq, hc]
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (entry_error _ _ (hb r i) (hd i)) _
    _ ≤ _ := by
      simp only [sum_const,card_univ,nsmul_eq_mul,← mul_assoc]
      have size : (Fintype.card T : ℝ) * (Fintype.card I : ℝ) ≤ 2^20 := by
        exact_mod_cast hsize
      exact (mul_le_mul_of_nonneg_right size (sq_nonneg _)).trans (by norm_num)

variable [DecidableEq T] [Fintype J]

/-- The non-rational error hypothesis is removed using the supplied
integral coordinates of the selected reference rows. -/
theorem correct_for_dyadic (V : Matrix I L ℂ) (F₀ : Matrix I P ℂ)
    (cov : covers V F₀) (d : I → ℤ)
    (row : T → L ⊕ L) (pivot : T ↪ I) (c : T → I → R)
    (X : Matrix T T ℝ) (Y : Matrix I J ℝ)
    (rankV : (parts V).rank ≤ Fintype.card T)
    (hsize : Fintype.card T * Fintype.card I ≤ 2^20)
    (hc : ∀ r i, parts V (row r) i = evalR (c r i) / 4^11)
    (hb : ∀ r i, bounded (c r i)) (hd : ∀ i, |d i| ≤ 2^16)
    (hX : sq X ≤ 2^40) (hY : sq Y ≤ 40^2)
    (hB : sq (X * (truncatedRows c d).submatrix id pivot - 1) ≤ 1 / 16)
    (hR : sq (X * truncatedRows c d * Y) ≤ 1 / 2^54) :
    ∃ K : Matrix I J ℝ, (∀ j p, ∑ i, (((d i : ℝ) * K i j : ℝ) : ℂ) * F₀ i p = 0) ∧
      sq (K - Y) ≤ 1 / 2^50 :=
  correct_for_columns V F₀ cov (fun i => (d i : ℝ)) row pivot X Y (truncatedRows c d)
    rankV hX hY (truncation_sq V row c d hsize hc hb hd) hB hR

end Sic4.Anchor.Correction

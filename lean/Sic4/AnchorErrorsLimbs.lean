import Sic4.AnchorErrorsInteger

/-!
# Signed radix decomposition for the fixed-point products

All divisions are Euclidean divisions by a positive integer. The two
low limbs are residues, and the high limb is signed. Each of the nine
partial dot products is summed before its shift. Only three of the
shifts discard bits. Arithmetic here is over unbounded integers.
-/

namespace Sic4.Anchor.Round
open Finset

def lo (z : ℤ) : ℤ := z % 2^20
def mid (z : ℤ) : ℤ := z / 2^20 % 2^20
def hi (z : ℤ) : ℤ := z / 2^40

theorem rebuild (z : ℤ) : lo z + 2^20 * mid z + 2^40 * hi z = z := by
  unfold lo mid hi
  norm_num
  omega

variable {ι μ ν κ : Type*} [Fintype ι]

def dots (x y : ι → ℤ) (f g : ℤ → ℤ) : ℤ := ∑ i, f (x i) * g (y i)

def exactHigh (x y : ι → ℤ) : ℤ :=
  dots x y lo hi + dots x y mid mid + dots x y hi lo +
  2^20 * (dots x y mid hi + dots x y hi mid) + 2^40 * dots x y hi hi

def fixed (x y : ι → ℤ) : ℤ :=
  dots x y lo lo / 2^40 + dots x y lo mid / 2^20 +
  dots x y mid lo / 2^20 + exactHigh x y

theorem dot_expansion (x y : ι → ℤ) :
    (∑ i, x i * y i) = dots x y lo lo + 2^20 * (dots x y lo mid + dots x y mid lo) +
      2^40 * exactHigh x y := by
  simp only [exactHigh, dots, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  calc
    _ = (lo (x i) + 2^20 * mid (x i) + 2^40 * hi (x i)) *
        (lo (y i) + 2^20 * mid (y i) + 2^40 * hi (y i)) := by rw [rebuild,rebuild]
    _ = _ := by ring

/-- Error measured before the 40-bit shift. -/
theorem dot_deficit (x y : ι → ℤ) :
    0 ≤ (∑ i, x i * y i) - 2^40 * fixed x y ∧
    (∑ i, x i * y i) - 2^40 * fixed x y < 3*2^40 := by
  rw [dot_expansion, fixed]
  norm_num
  omega

def nearest (z : ℤ) := (z + 2^15) / 2^16

theorem nearest_deficit (z : ℤ) :
    -(2^15) ≤ z - 2^16 * nearest z ∧ z - 2^16 * nearest z ≤ 2^15 := by
  unfold nearest
  norm_num
  omega

noncomputable section

def val40 (x : ℤ) : ℝ := x / 2^40
def val24 (x : ℤ) : ℝ := x / 2^24

theorem fixed_error (x y : ι → ℤ) :
    |(∑ i, val40 (x i) * val40 (y i)) - val40 (fixed x y)| ≤ 3/2^40 := by
  have eq : (∑ i, val40 (x i) * val40 (y i)) = ((∑ i, x i * y i : ℤ) : ℝ) / 2^80 := by
    simp only [val40, Int.cast_sum, Int.cast_mul, sum_div]
    refine sum_congr rfl fun _ _ => ?_
    ring
  have hn : (0 : ℝ) ≤ ((∑ i, x i * y i : ℤ) : ℝ) - 2^40 * (fixed x y : ℝ) := by
    exact_mod_cast (dot_deficit x y).1
  have hu : ((∑ i, x i * y i : ℤ) : ℝ) - 2^40 * (fixed x y : ℝ) < 3*2^40 := by
    exact_mod_cast (dot_deficit x y).2
  rw [eq,val40,abs_le]
  constructor <;> linarith only [hn,hu]

theorem nearest_error (z : ℤ) :
    |val40 z - val24 (nearest z)| ≤ 1 / 2^25 := by
  have hn : -(2^15 : ℝ) ≤ (z : ℝ) - 2^16 * (nearest z : ℝ) := by
    exact_mod_cast (nearest_deficit z).1
  have hu : (z : ℝ) - 2^16 * (nearest z : ℝ) ≤ 2^15 := by
    exact_mod_cast (nearest_deficit z).2
  rw [val40,val24,abs_le]
  constructor <;> linarith only [hn,hu]

end

/-- Compute a block by two fixed-point dot products and nearest rounding. -/
def product (Y : ι → ν → ℤ) (H : μ → ι → κ → ℤ) (i : ν) (j : μ) (a : κ) :=
  fixed (fun l => Y l i) (fun l => H j l a)

def rounded (Y : ι → ν → ℤ) (H : ι → ι → κ → ℤ) (i j : ν) (a : κ) :=
  nearest (product Y (product Y H) i j a)

/-- Entrywise upper bound for magnitudes at denominator 2^12. -/
def ceiling12 (z : ℤ) : ℤ := (|z| + 2^28 - 1) / 2^28

def estimate [Fintype κ] (H : ι → ι → κ → ℤ) : ℤ :=
  ∑ i, ∑ j, ∑ a, ceiling12 (H i j a) ^ 2

def kernelGram [Fintype ν] (Y : ι → ν → ℤ) : ℤ := ∑ i, ∑ j, Y i j ^ 2

noncomputable section

def mat40 (Y : ι → ν → ℤ) (i : ι) (j : ν) : ℝ := val40 (Y i j)

def arr40 (H : ι → μ → κ → ℤ) (i : ι) (j : μ) (a : κ) : ℝ := val40 (H i j a)

theorem ceiling12_bound (z : ℤ) : |val40 z| ≤ (ceiling12 z : ℝ) / 2^12 := by
  have t : |z| ≤ 2^28 * ceiling12 z := by
    unfold ceiling12
    norm_num
    omega
  have r : |(z : ℝ)| ≤ 2^28 * (ceiling12 z : ℝ) := by exact_mod_cast t
  rw [val40,abs_div,abs_of_pos (by positivity : (0 : ℝ) < 2^40)]
  linarith only [r]

theorem estimate_bound [Fintype κ] (H : ι → ι → κ → ℤ)
    (test : estimate H ≤ (512 * 2^12)^2) :
    tensor (arr40 H) ≤ 512^2 := by
  calc
    _ ≤ (estimate H : ℝ) / 2^24 := by
      simp only [tensor,sqNorm,arr40,estimate,Int.cast_sum,Int.cast_pow,sum_div]
      refine sum_le_sum fun i _ => sum_le_sum fun j _ => sum_le_sum fun a _ => ?_
      have t := pow_le_pow_left₀ (abs_nonneg _) (ceiling12_bound (H i j a)) 2
      rw [sq_abs] at t
      exact t.trans_eq (by ring)
    _ ≤ _ := by
      have t : (estimate H : ℝ) ≤ (512 * 2^12)^2 := by exact_mod_cast test
      linarith only [t]

theorem kernel_bound [Fintype ν] (Y : ι → ν → ℤ)
    (test : kernelGram Y ≤ (40 * 2^40)^2) :
    rect (mat40 Y) ≤ 40^2 := by
  have eq : rect (mat40 Y) = (kernelGram Y : ℝ) / 2^80 := by
    simp only [rect, mat40, val40, kernelGram, Int.cast_sum, Int.cast_pow, sum_div]
    refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
    ring
  have t : (kernelGram Y : ℝ) ≤ (40 * 2^40)^2 := by exact_mod_cast test
  rw [eq]
  linarith only [t]

theorem product_error (Y : ι → ν → ℤ) (H : μ → ι → κ → ℤ) (i : ν) (j : μ) (a : κ) :
    |applyT (mat40 Y) (flip (arr40 H)) i j a - arr40 (product Y H) i j a| ≤ 3/2^40 :=
  fixed_error (fun l => Y l i) (fun l => H j l a)

theorem rounded_error (Y : ι → ν → ℤ) (H : ι → ι → κ → ℤ) (i j : ν) (a : κ) :
    |applyT (mat40 Y) (flip (arr40 (product Y H))) i j a - val24 (rounded Y H i j a)|
      ≤ 3/2^40 + 1/2^25 :=
  (abs_sub_le _ (arr40 (product Y (product Y H)) i j a) _).trans
    (add_le_add (product_error Y (product Y H) i j a)
      (nearest_error (product Y (product Y H) i j a)))

variable [Fintype ν] [Fintype κ]

/-- Supply the local hypotheses for error propagation from integer inputs. -/
theorem limb_bounds (K : ι → ν → ℝ) (Y : ι → ν → ℤ) (B : ι → ι → κ → ℝ)
    (H : ι → ι → κ → ℤ) (hi : Fintype.card ι ≤ 242) (hj : Fintype.card ν ≤ 242)
    (hy : kernelGram Y ≤ (40 * 2^40)^2)
    (hk : rect (K - mat40 Y) ≤ (1/2^25)^2) (hs : estimate H ≤ (512 * 2^12)^2)
    (he : ∀ i j a, |B i j a - val40 (H i j a)| ≤ 1/2^40) :
    Bounds K (mat40 Y) B (arr40 H) (arr40 (product Y H))
      (fun i j a => val24 (rounded Y H i j a)) :=
  ⟨hi,hj,kernel_bound Y hy,hk,estimate_bound H hs,he,product_error Y H,rounded_error Y H⟩

end

end Sic4.Anchor.Round

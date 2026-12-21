import Sic4.AnchorCorrection
import Sic4.AnchorGram

/-! The kernel constraints use the real and imaginary parts of the
representative columns. Correcting a real matrix against these constraints
suffices to annihilate all the original complex reference columns. -/
noncomputable section
namespace Sic4.Anchor.Correction
open Finset Matrix

variable {I J R L P : Type*} [Fintype I] [DecidableEq I]

/-- The first copy of the label set indexes real parts and the second
imaginary parts. The representative labels index columns of V. -/
def parts (V : Matrix I L ℂ) : Matrix (L ⊕ L) I ℝ :=
  Matrix.of fun z i => Sum.elim (fun a => (V i a).re) (fun a => (V i a).im) z

def scaled (V : Matrix I L ℂ) (d : I → ℝ) : Matrix (L ⊕ L) I ℝ :=
  parts V * diagonal d

theorem scaled_kills (V : Matrix I L ℂ) (F₀ : Matrix I P ℂ)
    (cov : covers V F₀) (d : I → ℝ) (K : Matrix I J ℝ)
    (h : scaled V d * K = 0) :
    ∀ j p, ∑ i, ((d i * K i j : ℝ) : ℂ) * F₀ i p = 0 := by
  intro j p
  obtain ⟨a,z,hz⟩ := cov p
  have real : (scaled V d * K) (Sum.inl a) j = 0 :=
    congrFun (congrFun h (Sum.inl a)) j
  have imag : (scaled V d * K) (Sum.inr a) j = 0 :=
    congrFun (congrFun h (Sum.inr a)) j
  rw [scaled, Matrix.mul_apply] at real imag
  simp only [Matrix.mul_diagonal, parts, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr] at real imag
  have van : ∑ i, ((d i * K i j : ℝ) : ℂ) * V i a = 0 := by
    apply Complex.ext
    · simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, Complex.zero_re]
      rw [← real]
      exact sum_congr rfl fun _ _ => by ring
    · simp only [Complex.im_sum, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, add_zero, Complex.zero_im]
      rw [← imag]
      exact sum_congr rfl fun _ _ => by ring
  calc
    _ = z * ∑ i, ((d i * K i j : ℝ) : ℂ) * V i a := by
      rw [mul_sum]
      exact sum_congr rfl fun i _ => by rw [hz i,mul_left_comm]
    _ = 0 := by rw [van,mul_zero]

variable [Fintype R] [DecidableEq R] [Fintype J]

/-- The returned real K approximates Y. The kernel used to compress
the original Gram matrices has entries d i times K i j. -/
theorem correct_for_columns (V : Matrix I L ℂ) (F₀ : Matrix I P ℂ)
    (cov : covers V F₀) (d : I → ℝ)
    (row : R → L ⊕ L) (pivot : R ↪ I)
    (X : Matrix R R ℝ) (Y : Matrix I J ℝ) (N₀ : Matrix R I ℝ)
    (rankV : (parts V).rank ≤ Fintype.card R)
    (hX : sq X ≤ 2^40) (hY : sq Y ≤ 40^2)
    (hN : sq ((scaled V d).submatrix row id - N₀) ≤ 1 / 2^160)
    (hB : sq (X * N₀.submatrix id pivot - 1) ≤ 1 / 16)
    (hR : sq (X * N₀ * Y) ≤ 1 / 2^54) :
    ∃ K : Matrix I J ℝ, (∀ j p, ∑ i, ((d i * K i j : ℝ) : ℂ) * F₀ i p = 0) ∧
      sq (K - Y) ≤ 1 / 2^50 := by
  have rk : (scaled V d).rank ≤ Fintype.card R :=
    (Matrix.rank_mul_le_left (parts V) (diagonal d)).trans rankV
  obtain ⟨K,h,e⟩ := correct_of_truncation (scaled V d) row pivot X Y N₀ rk hX hY hN hB hR
  exact ⟨K, scaled_kills V F₀ cov d K h,e⟩

end Sic4.Anchor.Correction

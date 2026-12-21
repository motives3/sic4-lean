import Sic4.FourierKernel

/-! Recovering the residue of a Fourier triple from a weighted
double-difference identity. The row and column versions allow
different choices of the primitive cube root. -/

namespace Sic4.PoleFourierForm
open FourierKernel

variable {F : Type*} [Field F] [CharZero F]
  {w : Fin 3 → F} {D : Fin 3 → Fin 3 → F}

/-- The two moments fix the weight vector up to scale and the choice
of primitive cube root. The displayed mode is reciprocal to the weights. -/
theorem normalize (hw : ∀ i, w i ≠ 0) (hs : ∑ i, w i = 0)
    (hq : ∑ i, (w i)^2 = 0) :
    ∃ e : F, e^2 + e + 1 = 0 ∧ ∀ i, mode e i * w i = w 0 := by
  rw [Fin.sum_univ_three] at hs hq
  let e := w 1 / w 0
  have h1 : e * w 0 = w 1 := div_mul_cancel₀ _ (hw 0)
  have he : e^2 + e + 1 = 0 := by
    apply mul_right_cancel₀ (pow_ne_zero 2 (hw 0))
    rw [zero_mul]
    apply mul_left_cancel₀ (by norm_num : (2 : F) ≠ 0)
    linear_combination hq + (w 0+w 1-w 2)*hs +
      2*(e*w 0+w 1+w 0)*h1
  have h2 : e^2 * w 0 = w 2 := by linear_combination w 0 * he - hs - h1
  refine ⟨e, he, fun i => ?_⟩
  fin_cases i
  · exact one_mul _
  · change e^2 * w 1 = w 0
    rw [← h1, ← mul_assoc, ← pow_succ, FourierScalars.cube_eq_one he, one_mul]
  · change e * w 2 = w 0
    rw [← h2, ← mul_assoc, ← pow_succ', FourierScalars.cube_eq_one he, one_mul]

private theorem distinct {e : F} (he : e^2 + e + 1 = 0) :
    Function.Injective (mode e) := by
  have h0 : e ≠ 0 := by intro h; rw [h] at he; norm_num at he
  have h1 : e ≠ 1 := by intro h; rw [h] at he; norm_num at he
  have h2 : e^2 ≠ 1 := by
    intro h
    apply h1
    linear_combination (e-1)*he - e*h
  have h3 : e^2 ≠ e := by
    intro h
    apply h1
    apply mul_left_cancel₀ h0
    rw [← pow_two, h, mul_one]
  intro i j h
  fin_cases i <;> fin_cases j
  · rfl
  · exact (h2 h.symm).elim
  · exact (h1 h.symm).elim
  · exact (h2 h).elim
  · rfl
  · exact (h3 h).elim
  · exact (h1 h).elim
  · exact (h3 h.symm).elim
  · rfl

/-- The opposite product equation is a homogeneous quadratic in the
two differences. This also covers coinciding indices. -/
private theorem differences {e : F} (he : e^2 + e + 1 = 0)
    (hp : ∀ i j, i ≠ j → D i j * D j i = 1/5)
    {f : Fin 3 → F} (hf : ∀ i j, D i j * mode e j = f i - f j + mode e j)
    (i j : Fin 3) :
    (mode e i - mode e j)^2 +
      15 * (2 * (f i - f j) - (mode e i - mode e j))^2 = 0 := by
  by_cases h : i = j
  · subst j
    ring
  have hu : (mode e i)^2 + mode e i * mode e j + (mode e j)^2 = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr ((distinct he).ne h))
    linear_combination mode_cube he i - mode_cube he j
  have hprod :
      (f i - f j + mode e j) * (f j - f i + mode e i) =
        1/5 * (mode e i * mode e j) := by
    rw [← hf, ← hf, ← hp i j h]
    ring
  linear_combination 16*hu - 60*hprod

/-- Polarizing the quadratic at three points makes their two
differences proportional. -/
private theorem proportional {x y z t : F} (hn : x ≠ 0)
    (ha : x^2 + 15*y^2 = 0) (hb : z^2 + 15*t^2 = 0)
    (hc : (x-z)^2 + 15*(y-t)^2 = 0) : z*y = x*t := by
  have hm : x*z + 15*y*t = 0 := by
    apply mul_left_cancel₀ (by norm_num : (2 : F) ≠ 0)
    linear_combination ha + hb - hc
  apply mul_left_cancel₀ hn
  linear_combination y*hm - t*ha

/-- A single affine slope works simultaneously for the three pairs. -/
private theorem slope {e : F} (he : e^2 + e + 1 = 0)
    (hp : ∀ i j, i ≠ j → D i j * D j i = 1/5)
    {f : Fin 3 → F} (hf : ∀ i j, D i j * mode e j = f i - f j + mode e j) :
    ∃ t : F, 15*t*(1-t) = 4 ∧
      ∀ i j, f i - f j = t * (mode e i - mode e j) := by
  let x := fun i => mode e i - mode e 0
  let y := fun i => 2 * (f i - f 0) - x i
  have q (i) : (x i)^2 + 15*(y i)^2 = 0 := differences he hp hf i 0
  have qd (i) : (x 1 - x i)^2 + 15*(y 1 - y i)^2 = 0 := by
    dsimp only [y, x]
    linear_combination differences he hp hf 1 i
  have hn : x 1 ≠ 0 := sub_ne_zero.mpr ((distinct he).ne (by decide))
  let t := (f 1 - f 0) / x 1
  have h1 : t * x 1 = f 1 - f 0 := div_mul_cancel₀ _ hn
  have affine (i : Fin 3) : f i - f 0 = t * x i := by
    have h := proportional hn (q 1) (q i) (qd i)
    dsimp only [y] at h
    apply mul_left_cancel₀ (mul_ne_zero (show (2 : F) ≠ 0 by norm_num) hn)
    linear_combination -h - 2*x i*h1
  refine ⟨t, ?_, ?_⟩
  · have h := q 1
    dsimp only [y] at h
    rw [← h1] at h
    apply mul_left_cancel₀ (pow_ne_zero 2 hn)
    apply mul_left_cancel₀ (by norm_num : (4 : F) ≠ 0)
    linear_combination -h
  · intro i j
    dsimp only [x] at affine
    linear_combination affine i - affine j

/-- Recovery from weighted column differences. In fact only those
differences with the second row index equal to the first column
index and the second column index equal to zero are used. -/
theorem column_form (hw : ∀ i, w i ≠ 0) (hs : ∑ i, w i = 0)
    (hq : ∑ i, (w i)^2 = 0) (hd : ∀ i, D i i = 1)
    (hp : ∀ i j, i ≠ j → D i j * D j i = 1/5)
    (h : ∀ i i' j j', D i j * w j' - D i j' * w j -
      D i' j * w j' + D i' j' * w j = 0) :
    ∃ e k : F, e^2 + e + 1 = 0 ∧ 15*k*(1-k) = 4 ∧
      ∀ i j, D i j = H e k i j := by
  obtain ⟨e, he, hu⟩ := normalize hw hs hq
  let f := fun i => D i 0
  have hf (i j : Fin 3) : D i j * mode e j = f i - f j + mode e j := by
    have g := h i j j 0
    rw [hd, ← hu j] at g
    dsimp only [f]
    apply mul_right_cancel₀ (hw j)
    linear_combination g
  obtain ⟨t, ht, hg⟩ := slope he hp hf
  refine ⟨e, 1-t, he, ?_, ?_⟩
  · linear_combination ht
  · intro i j
    apply mul_right_cancel₀ (mode_ne he j)
    rw [hf, hg, H, add_mul, mul_assoc (1-(1-t)), div_mul_cancel₀ _ (mode_ne he j)]
    ring

omit [CharZero F] in
/-- Transposition exchanges the two primitive cube roots. -/
theorem transpose_form {e : F} (he : e^2 + e + 1 = 0) (k : F) (i j : Fin 3) :
    H e k j i = H (e^2) k i j := by
  have hm (r : Fin 3) : mode (e^2) r = (mode e r)⁻¹ := by
    rw [mode_inv he]
    fin_cases r
    · exact (one_pow 2).symm
    · rfl
    · rfl
  rw [H, H, hm, hm, div_eq_mul_inv, div_eq_mul_inv, inv_inv,
    mul_comm ((mode e i)⁻¹)]

/-- Recovery from weighted row differences. -/
theorem row_form (hw : ∀ i, w i ≠ 0) (hs : ∑ i, w i = 0)
    (hq : ∑ i, (w i)^2 = 0) (hd : ∀ i, D i i = 1)
    (hp : ∀ i j, i ≠ j → D i j * D j i = 1/5)
    (h : ∀ i i' j j', D i j * w i' - D i j' * w i' -
      D i' j * w i + D i' j' * w i = 0) :
    ∃ e k : F, e^2 + e + 1 = 0 ∧ 15*k*(1-k) = 4 ∧
      ∀ i j, D i j = H e k i j := by
  have hcol : ∀ i i' j j', D j i * w j' - D j' i * w j -
      D j i' * w j' + D j' i' * w j = 0 := by
    intro i i' j j'
    linear_combination h j j' i i'
  obtain ⟨e, k, he, hk, hD⟩ := column_form (D := fun i j => D j i) hw hs hq hd
    (fun i j hne => hp j i (Ne.symm hne)) hcol
  refine ⟨e^2, k, ?_, hk, fun i j => (hD j i).trans (transpose_form he k i j)⟩
  linear_combination (e^2-e+1)*he

end Sic4.PoleFourierForm

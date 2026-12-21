import Sic4.LinkWalsh
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! Exact reduction of Walsh coefficients. A left inverse of a rectangular
matrix at one modular evaluation certifies injectivity of the corresponding
complex matrix. -/
noncomputable section
namespace Sic4.Anchor

open Link.WalshCheck
open Matrix
open scoped Matrix

set_option maxHeartbeats 1500000
set_option maxRecDepth 3500

/-- Multiplication by 2 + √5 reduces the absolute second coefficient
of a nontrivial zero representation. -/
private theorem independent (x y : ℤ) (h : (x : ℝ) + y * Real.sqrt 5 = 0) :
    x = 0 ∧ y = 0 := by
  by_cases hy : y = 0
  · subst y
    simp at h
    exact ⟨h, rfl⟩
  have lt : (x+2*y).natAbs < y.natAbs := by
    have e : ((x+2*y : ℤ) : ℝ) = -((y : ℝ) * (Real.sqrt 5 - 2)) := by
      push_cast
      linarith
    have a : 2 < Real.sqrt 5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    have b : Real.sqrt 5 < 3 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have ht : |((x+2*y : ℤ) : ℝ)| < |(y : ℝ)| := by
      rw [e, abs_neg, abs_mul, abs_of_pos (sub_pos.mpr a)]
      exact mul_lt_of_lt_one_right (abs_pos.mpr (Int.cast_ne_zero.mpr hy)) (by linarith)
    rw [← Nat.cast_lt (α := ℤ), Int.natCast_natAbs, Int.natCast_natAbs]
    exact_mod_cast ht
  have e : ((2*x+5*y : ℤ) : ℝ) + ((x+2*y : ℤ) : ℝ) * Real.sqrt 5 = 0 := by
    push_cast
    linear_combination (2+Real.sqrt 5)*h - (y : ℝ)*Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
  obtain ⟨h₁,h₂⟩ := independent _ _ e
  omega
termination_by y.natAbs

private theorem evalQ_zero (a : Q) (h : evalQ a = 0) : a = 0 := by
  obtain ⟨hx,hy⟩ := independent a.1 a.2 h
  exact Prod.ext hx hy

private theorem evalQ_inj : Function.Injective evalQ := by
  intro a b h
  apply sub_eq_zero.mp
  apply evalQ_zero
  simp only [evalQ, Prod.fst_sub, Prod.snd_sub, Int.cast_sub] at h ⊢
  linear_combination h

private def alt (a : Q) : ℝ := a.1 - a.2 * Real.sqrt 5

private theorem alt_mul (a b : Q) : alt (mulQ a b) = alt a * alt b := by
  simp [alt, mulQ]
  linear_combination -(a.2 : ℝ) * (b.2 : ℝ) * Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)

/-- The conjugate of 2 + √5 is negative. Thus squaring a linear relation
over the quadratic subfield rules out a nonzero amplitude coefficient. -/
private theorem evalR_zero (r : R) (h : evalR r = 0) : r = 0 := by
  obtain ⟨a,b⟩ := r
  change evalQ a + evalQ b * Walsh.amplitude = 0 at h
  have e : mulQ a a = mulQ (2,1) (mulQ b b) := by
    apply evalQ_inj
    rw [valQ_mul, valQ_mul, valQ_mul, show evalQ (2,1) = 2 + Real.sqrt 5 by norm_num [evalQ],
      ← Walsh.amplitude_eq, show evalQ a = -(evalQ b * Walsh.amplitude) by linarith]
    ring
  have c := congrArg alt e
  rw [alt_mul, alt_mul, alt_mul, show alt (2,1) = 2 - Real.sqrt 5 by norm_num [alt]] at c
  have neg : 2 - Real.sqrt 5 < 0 := by
    rw [sub_neg, Real.lt_sqrt (by norm_num)]
    norm_num
  have z : alt b = 0 := by
    by_contra nz
    exact (mul_neg_of_neg_of_pos neg (mul_self_pos.mpr nz)).not_ge
      (c ▸ mul_self_nonneg (alt a))
  have bz : b = 0 := by
    have e' : (b.1, -b.2) = (0 : Q) := evalQ_zero _ (by simpa [evalQ, alt, sub_eq_add_neg] using z)
    have c' : b.1 = 0 ∧ b.2 = 0 := by simpa using e'
    exact Prod.ext c'.1 c'.2
  subst b
  simp [show evalQ 0 = 0 by simp [evalQ]] at h
  exact Prod.ext (evalQ_zero a h) rfl

theorem walsh_eval_injective : Function.Injective evalC := by
  intro a b h
  have z : evalC (a + -b) = 0 := by rw [valC_add, valC_neg, h, add_neg_cancel]
  have z₁ : evalR (a + -b).1 = 0 := congrArg Complex.re z
  have z₂ : evalR (a + -b).2 = 0 := congrArg Complex.im z
  apply sub_eq_zero.mp
  rw [sub_eq_add_neg]
  exact Prod.ext (evalR_zero _ z₁) (evalR_zero _ z₂)

private def modQ (a : Q) : ZMod 181 := a.1 + a.2 * 27
private def modR (a : R) : ZMod 181 := modQ a.1 + modQ a.2 * 36

/-- Send √5, √(2 + √5), i to 27,36,19 in the given order. -/
def mod181 (a : C) : ZMod 181 := modR a.1 + modR a.2 * 19

private theorem modQ_add (a b : Q) : modQ (a+b) = modQ a + modQ b := by
  simp [modQ]
  ring

private theorem modQ_mul (a b : Q) : modQ (mulQ a b) = modQ a * modQ b := by
  have e : (27 : ZMod 181)^2 = 5 := by decide +kernel
  simp [modQ, mulQ]
  linear_combination -(a.2 : ZMod 181) * (b.2 : ZMod 181) * e

private theorem modR_add (a b : R) : modR (a+b) = modR a + modR b := by
  simp [modR, modQ_add]
  ring

private theorem modR_neg (a : R) : modR (-a) = -modR a := by
  simp [modR, modQ]
  ring

private theorem modR_mul (a b : R) : modR (mulR a b) = modR a * modR b := by
  have e : (36 : ZMod 181)^2 = modQ (2,1) := by decide +kernel
  simp only [modR, mulR, modQ_add, modQ_mul]
  linear_combination -modQ a.2 * modQ b.2 * e

theorem mod181_add (a b : C) : mod181 (a+b) = mod181 a + mod181 b := by
  simp [mod181, modR_add]
  ring

theorem mod181_mul (a b : C) : mod181 (mulC a b) = mod181 a * mod181 b := by
  have e : (19 : ZMod 181)^2 = -1 := by decide +kernel
  simp only [mod181, mulC, sub_eq_add_neg, modR_add, modR_neg, modR_mul]
  linear_combination -modR a.2 * modR b.2 * e

private theorem evalC_one : evalC (intC 1) = 1 := by
  apply Complex.ext <;> norm_num [evalC,evalR,evalQ,intC]

private def coeffRing : Subring ℂ where
  carrier := Set.range evalC
  zero_mem' := ⟨0, by apply Complex.ext <;> simp [evalC,evalR,evalQ]⟩
  one_mem' := ⟨intC 1, evalC_one⟩
  add_mem' := by
    rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩
    exact ⟨a+b, valC_add a b⟩
  neg_mem' := by
    rintro _ ⟨a,rfl⟩
    exact ⟨-a, valC_neg a⟩
  mul_mem' := by
    rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩
    exact ⟨mulC a b, valC_mul a b⟩

private def integral (a : C) : coeffRing := ⟨evalC a, a, rfl⟩

private theorem preimage (x : coeffRing) : ∃ a : C, integral a = x := by
  obtain ⟨a,e⟩ : ∃ a, evalC a = (x : ℂ) := x.property
  exact ⟨a, Subtype.ext e⟩

private def reduce (x : coeffRing) : ZMod 181 := mod181 (preimage x).choose

private theorem reduce_integral (a : C) : reduce (integral a) = mod181 a := by
  apply congrArg mod181
  exact walsh_eval_injective (congrArg Subtype.val (preimage (integral a)).choose_spec)

private def reduction : coeffRing →+* ZMod 181 where
  toFun := reduce
  map_zero' := by
    have h : (0 : coeffRing) = integral 0 := by
      apply Subtype.ext
      change (0 : ℂ) = evalC 0
      apply Complex.ext <;> simp [evalC,evalR,evalQ]
    rw [h,reduce_integral]
    decide +kernel
  map_one' := by
    rw [show (1 : coeffRing) = integral (intC 1) from Subtype.ext evalC_one.symm,
      reduce_integral]
    decide +kernel
  map_add' := by
    intro x y
    obtain ⟨a,rfl⟩ := preimage x
    obtain ⟨b,rfl⟩ := preimage y
    rw [show integral a + integral b = integral (a+b) from Subtype.ext (valC_add a b).symm,
      reduce_integral, reduce_integral, reduce_integral, mod181_add]
  map_mul' := by
    intro x y
    obtain ⟨a,rfl⟩ := preimage x
    obtain ⟨b,rfl⟩ := preimage y
    rw [show integral a * integral b = integral (mulC a b) from Subtype.ext (valC_mul a b).symm,
      reduce_integral, reduce_integral, reduce_integral, mod181_mul]

/-- A modular left inverse for a scaled matrix proves injectivity before
scaling. This does not require the scale to be integral. -/
theorem lift_rank {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]
    (A : Matrix I J C) (M : Matrix I J ℂ) (scale : ℂ)
    (scaled : ∀ i j, evalC (A i j) = scale * M i j)
    (B : Matrix J I (ZMod 181)) (left : B * A.map mod181 = 1) :
    Function.Injective M.mulVec := by
  let X : Matrix I J coeffRing := A.map integral
  let Y : Matrix J I coeffRing := B.map (fun x => (x.val : coeffRing))
  have xmin : X.map reduction = A.map mod181 := by
    exact Matrix.ext fun i j => reduce_integral (A i j)
  have ymin : Y.map reduction = B := by
    refine Matrix.ext fun i j => ?_
    change reduction ((B i j).val : coeffRing) = _
    rw [map_natCast, ZMod.natCast_zmod_val]
  have det : (Y * X).det ≠ 0 := by
    intro hz
    have e := congrArg reduction hz
    rw [RingHom.map_det, map_zero] at e
    change ((Y * X).map reduction).det = 0 at e
    rw [Matrix.map_mul, ymin, xmin, left, Matrix.det_one] at e
    exact (by decide : (1 : ZMod 181) ≠ 0) e
  have xval : X.map coeffRing.subtype = scale • M :=
    Matrix.ext fun i j => scaled i j
  have unit : IsUnit (Y.map coeffRing.subtype * (scale • M)) := by
    rw [← xval, ← Matrix.map_mul, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    change (coeffRing.subtype.mapMatrix (Y * X)).det ≠ 0
    rw [← RingHom.map_det]
    exact fun h => det (Subtype.ext h)
  intro x y he
  apply Matrix.mulVec_injective_iff_isUnit.mpr unit
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.smul_mulVec, Matrix.smul_mulVec, he]

end Sic4.Anchor

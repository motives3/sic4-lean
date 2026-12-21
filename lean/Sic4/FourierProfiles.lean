import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Scalar profile recovery for adjacent Fourier triples.
The two lists are represented on each block in the surviving modes.
They need not be normalized and may each vanish on a whole block. -/

namespace Sic4.FourierProfiles

variable {F : Type*} [Field F]

/-- A nonzero scalar multiple of the indicated mode. -/
def PureMode (u x : Fin 3 → F) : Prop :=
  ∃ s : F, s ≠ 0 ∧ ∀ i, x i = s * u i

/-- One block of the leading column and leading row. Distinct nonzero
entries suffice for the interpolation, in any ordering. -/
structure Block (u x y : Fin 3 → F) (A B C D : F) : Prop where
  nz : ∀ i, u i ≠ 0
  inj : Function.Injective u
  left : ∀ i, x i = A + B * u i
  right : ∀ i, y i = C + D / u i

variable {u x y : Fin 3 → F} {A B C D t : F}

theorem PureMode.nonzero (h : PureMode u x) (hu : ∀ i, u i ≠ 0) (i : Fin 3) :
    x i ≠ 0 := by
  obtain ⟨s,hs,hx⟩ := h
  rw [hx]
  exact mul_ne_zero hs (hu i)

theorem PureMode.ratio (h : PureMode u x) (i j : Fin 3) : x i / x j = u i / u j := by
  obtain ⟨s,hs,hx⟩ := h
  rw [hx, hx, mul_div_mul_left _ _ hs]

/-- In the reciprocal row profile the ratios are read in reverse order. -/
theorem PureMode.reversed_ratio (h : PureMode u⁻¹ y) (i j : Fin 3) :
    y j / y i = u i / u j := by
  rw [h.ratio, Pi.inv_apply, Pi.inv_apply, div_eq_mul_inv, inv_inv,
    mul_comm, ← div_eq_mul_inv]

namespace Block

/-- An arbitrary permutation of the three distinct roots is admissible.
This constructor uses the order of `FourierKernel.mode`. -/
theorem of_root [CharZero F] {e : F} (he : e^2 + e + 1 = 0)
    (hx : ∀ i, x i = A + B * ![1, e^2, e] i)
    (hy : ∀ i, y i = C + D / ![1, e^2, e] i) :
    Block ![1, e^2, e] x y A B C D := by
  have he0 : e ≠ 0 := by intro h; rw [h] at he; norm_num at he
  have he1 : e ≠ 1 := by intro h; rw [h] at he; norm_num at he
  have he2 : e^2 ≠ 1 := by
    intro h
    apply he1
    linear_combination (e-1)*he - e*h
  have he3 : e^2 ≠ e := by
    intro h
    apply he1
    apply mul_left_cancel₀ he0
    rw [← pow_two, h, mul_one]
  refine ⟨?_, ?_, hx, hy⟩
  · intro i
    fin_cases i
    · exact one_ne_zero
    · exact pow_ne_zero 2 he0
    · exact he0
  · intro i j h
    fin_cases i <;> fin_cases j
    · rfl
    · exact (he2 h.symm).elim
    · exact (he1 h.symm).elim
    · exact (he2 h).elim
    · rfl
    · exact (he3 h).elim
    · exact (he1 h).elim
    · exact (he3 h.symm).elim
    · rfl

variable (h : Block u x y A B C D)
include h

/-- After clearing the denominator the constant product yields a quadratic
with three different roots. All its coefficients are zero. -/
theorem coefficients (hp : ∀ i, x i * y i = t) :
    B * C = 0 ∧ A * D = 0 ∧ A * C + B * D = t := by
  have poly (i : Fin 3) :
      B*C*(u i)^2 + (A*C+B*D-t)*u i + A*D = 0 := by
    have p := hp i
    rw [h.left, h.right] at p
    linear_combination u i*p - (A+B*u i)*(div_mul_cancel₀ D (h.nz i))
  have diff (i j : Fin 3) (hne : i ≠ j) :
      B*C*(u i+u j) + (A*C+B*D-t) = 0 := by
    exact (mul_eq_zero.mp (show (u i-u j) * (B*C*(u i+u j) + (A*C+B*D-t)) = 0 by
      linear_combination poly i - poly j)).resolve_left (sub_ne_zero.mpr (h.inj.ne hne))
  have d1 := diff 0 1 (by decide)
  have d2 := diff 0 2 (by decide)
  have bc : B*C = 0 := by
    exact (mul_eq_zero.mp (show (u 1-u 2)*(B*C) = 0 by
      linear_combination d1-d2)).resolve_left (sub_ne_zero.mpr (h.inj.ne (by decide)))
  rw [bc, zero_mul, zero_add] at d1
  have p := poly 0
  rw [bc, d1, zero_mul, zero_mul, zero_add, zero_add] at p
  exact ⟨bc, p, sub_eq_zero.mp d1⟩

/-- A nonzero common product forces the two constant modes or the two
opposite nonconstant modes. The proportionality constants are nonzero. -/
theorem constant_nonzero (ht : t ≠ 0) (hp : ∀ i, x i * y i = t) :
    (PureMode 1 x ∧ PureMode 1 y) ∨ (PureMode u x ∧ PureMode u⁻¹ y) := by
  obtain ⟨bc,ad,eq⟩ := h.coefficients hp
  by_cases ha : A = 0
  · rw [ha, zero_mul, zero_add] at eq
    have hb := left_ne_zero_of_mul (eq.trans_ne ht)
    have hd := right_ne_zero_of_mul (eq.trans_ne ht)
    have hc := (mul_eq_zero.mp bc).resolve_left hb
    right
    refine ⟨⟨B,hb,?_⟩, ⟨D,hd,?_⟩⟩
    · intro i
      rw [h.left, ha, zero_add]
    · intro i
      rw [h.right, hc, zero_add, div_eq_mul_inv, Pi.inv_apply]
  · have hd := (mul_eq_zero.mp ad).resolve_left ha
    rw [hd, mul_zero, add_zero] at eq
    have hc := right_ne_zero_of_mul (eq.trans_ne ht)
    have hb := (mul_eq_zero.mp bc).resolve_right hc
    left
    refine ⟨⟨A,ha,?_⟩, ⟨C,hc,?_⟩⟩
    · intro i
      rw [h.left, hb, zero_mul, add_zero, Pi.one_apply, mul_one]
    · intro i
      rw [h.right, hd, zero_div, add_zero, Pi.one_apply, mul_one]

/-- Disjoint supports on a triple force one entire block to vanish. -/
theorem zero_product (hp : ∀ i, x i * y i = 0) : x = 0 ∨ y = 0 := by
  obtain ⟨bc,ad,eq⟩ := h.coefficients hp
  by_cases ha : A = 0
  · by_cases hb : B = 0
    · left
      funext i
      rw [h.left, ha, hb, zero_mul, zero_add, Pi.zero_apply]
    · have hc := (mul_eq_zero.mp bc).resolve_left hb
      rw [ha, zero_mul, zero_add] at eq
      have hd := (mul_eq_zero.mp eq).resolve_left hb
      right
      funext i
      rw [h.right, hc, hd, zero_div, zero_add, Pi.zero_apply]
  · have hd := (mul_eq_zero.mp ad).resolve_left ha
    rw [hd, mul_zero, add_zero] at eq
    have hc := (mul_eq_zero.mp eq).resolve_left ha
    right
    funext i
    rw [h.right, hc, hd, zero_div, zero_add, Pi.zero_apply]

theorem left_pure (hx : x ≠ 0) (ha : A = 0) :
    PureMode u x ∧ ∀ i, x i ≠ 0 := by
  have hb : B ≠ 0 := by
    intro hb
    apply hx
    funext i
    rw [h.left, ha, hb, zero_mul, zero_add, Pi.zero_apply]
  have hp : PureMode u x := ⟨B, hb, fun i => by rw [h.left, ha, zero_add]⟩
  exact ⟨hp, hp.nonzero h.nz⟩

theorem right_pure (hy : y ≠ 0) (hc : C = 0) :
    PureMode u⁻¹ y ∧ ∀ i, y i ≠ 0 := by
  have hd : D ≠ 0 := by
    intro hd
    apply hy
    funext i
    rw [h.right, hc, hd, zero_div, zero_add, Pi.zero_apply]
  have hp : PureMode u⁻¹ y := ⟨D, hd, fun i => by
    rw [h.right, hc, zero_add, div_eq_mul_inv, Pi.inv_apply]⟩
  exact ⟨hp, hp.nonzero (fun i => inv_ne_zero (h.nz i))⟩

end Block

section Family

variable {ι : Type*} {U X Y : ι → Fin 3 → F} {a b c d : ι → F}

/-- A nonconstant endpoint may be witnessed either by the leading
column or by the leading row. In either case all three entries survive. -/
def Endpoint (u x y : Fin 3 → F) : Prop :=
  (PureMode u x ∧ ∀ i, x i ≠ 0) ∨ (PureMode u⁻¹ y ∧ ∀ i, y i ≠ 0)

/-- The two nonzero blocks have different indices. It suffices to
control the constant coefficients for such a pair of blocks. -/
theorem separated_endpoint
    (blocks : ∀ j, Block (U j) (X j) (Y j) (a j) (b j) (c j) (d j))
    (hx : X ≠ 0) (hy : Y ≠ 0) (hp : ∀ j i, X j i * Y j i = 0)
    (hcross : ∀ j k, j ≠ k → X j ≠ 0 → Y k ≠ 0 → a j * c k = 0) :
    ∃ j, Endpoint (U j) (X j) (Y j) := by
  obtain ⟨j,hj⟩ : ∃ j, X j ≠ 0 := by
    by_contra! h
    exact hx (funext h)
  obtain ⟨k,hk⟩ : ∃ k, Y k ≠ 0 := by
    by_contra! h
    exact hy (funext h)
  have hyj := ((blocks j).zero_product (hp j)).resolve_left hj
  have hne : j ≠ k := fun he => hk (he ▸ hyj)
  rcases mul_eq_zero.mp (hcross j k hne hj hk) with ha | hc
  · exact ⟨j, Or.inl ((blocks j).left_pure hj ha)⟩
  · exact ⟨k, Or.inr ((blocks k).right_pure hk hc)⟩

end Family

end Sic4.FourierProfiles

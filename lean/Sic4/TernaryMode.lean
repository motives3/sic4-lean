import Sic4.PoleMode
import Sic4.TernaryBlock

/-! In residue characteristic three the two weight moments force equal
products. Normalizing either border then gives the same affine block form. -/

namespace Sic4.PoleClass

open IsLocalRing FourierTail

section Field

variable {F : Type} [Field F] [CharP F 3]

private theorem equal_weights {w : Fin 3 → F} (hs : ∑ i, w i = 0)
    (hq : ∑ i, (w i)^2 = 0) (i j : Fin 3) : w i = w j := by
  have h3 : (3 : F) = 0 := by simpa using CharP.cast_eq_zero F 3
  simp only [Fin.sum_univ_succ, Fintype.sum_empty, add_zero] at hs hq
  change w 0 + (w 1 + w 2) = 0 at hs
  change w 0 ^ 2 + (w 1 ^ 2 + w 2 ^ 2) = 0 at hq
  have eq (k : Fin 3) : w 0 = w k := by
    fin_cases k
    · rfl
    · change w 0 = w 1
      apply sub_eq_zero.mp
      apply sq_eq_zero_iff.mp
      linear_combination 2 * hq - (w 0 + w 1 - w 2) * hs - (w 2)^2 * h3
    · change w 0 = w 2
      apply sub_eq_zero.mp
      apply sq_eq_zero_iff.mp
      linear_combination 2 * hq - (w 0 + w 2 - w 1) * hs - (w 1)^2 * h3
  exact (eq i).symm.trans (eq j)

/-- The double differences determine the block from one column.
Reciprocity fixes the two remaining offsets as opposite square roots of -1. -/
private theorem affine_form (D : Fin 3 → Fin 3 → F) (diag : ∀ i, D i i = 1)
    (opp : ∀ i j, i ≠ j → D i j * D j i = 1/5)
    (diff : ∀ i j, D i j - D i 0 - D 0 j + D 0 0 = 0) :
    ∃ e : F, e^2 = -1 ∧ ∀ i j, D i j = Ternary.H e i j := by
  have h3 : (3 : F) = 0 := by simpa using CharP.cast_eq_zero F 3
  have inv5 : (1 : F) / 5 = -1 := by
    have h5 : (5 : F) ≠ 0 := by
      intro z
      apply (one_ne_zero : (1 : F) ≠ 0)
      linear_combination 2 * h3 - z
    apply (div_eq_iff h5).mpr
    linear_combination 2 * h3
  let t (i) := D i 0 - 1
  have form (i j) : D i j = 1 + (t i - t j) := by
    dsimp only [t]
    linear_combination diff i j - diff j j + diag j
  have dist (i j) (ne : i ≠ j) : (t i - t j)^2 = -1 := by
    have e := opp i j ne
    rw [form i j, form j i, inv5] at e
    linear_combination h3 - e
  have t0 : t 0 = 0 := sub_eq_zero.mpr (diag 0)
  have t1 := dist 1 0 (by decide)
  have t2 := dist 2 0 (by decide)
  rw [t0, sub_zero] at t1 t2
  have neg : t 2 + t 1 = 0 := by
    apply sq_eq_zero_iff.mp
    linear_combination 2 * t2 + 2 * t1 - dist 2 1 (by decide) - h3
  have coeff (i : Fin 3) : t i = t 1 * (i.val : F) := by
    fin_cases i
    · simpa using t0
    · simp
    · change t 2 = t 1 * ((2 : ℕ) : F)
      rw [Nat.cast_ofNat]
      linear_combination neg - t 1 * h3
  refine ⟨t 1, t1, fun i j => ?_⟩
  rw [form, coeff i, coeff j, Ternary.H, mul_sub]

end Field

variable {K I : Type} [Field K] {V : ValuationSubring K}
    {R : Reciprocal K (1/5)} {δ : K} [Fintype I] {A : Part R V δ I}
    [CharP (ResidueField V) 3]

theorem Part.ternaryWeight (A : Part R V δ I) (q : Fin 3 ≃ I) (i j : Fin 3) :
    A.r (q i) * A.v (q i) = A.r (q j) * A.v (q j) :=
  equal_weights (w := fun k => A.r (q k) * A.v (q k)) (weights A q).2.1 (weights A q).2.2 i j

private theorem Good.ternaryGauge (h : Good A) (q : Fin 3 ≃ I)
    (g : Fin 3 → ResidueField V) (hg : ∀ i, g i ≠ 0)
    (out : ∀ i, g i * A.r (q i) = g 0 * A.r (q 0)) :
    ∃ (e : ResidueField V) (z : Fin 3 → K), e^2 = -1 ∧
      (∀ i, z i ≠ 0) ∧ (∀ i, Reduces V (z i) (g i)) ∧
      (∀ i j, Reduces V (z i * R.gram (A.label (q i)) (A.label (q j)) / z j)
        (Ternary.H e i j)) := by
  have prod (i) : g i * A.r (q i) * (A.v (q i) / g i) = A.r (q i) * A.v (q i) := by
    field_simp [hg i]
  have inc (i) : A.v (q i) / g i = A.v (q 0) / g 0 := by
    apply mul_left_cancel₀ (mul_ne_zero (hg 0) (A.rn (q 0)))
    have p := prod i
    rw [out i] at p
    exact p.trans ((A.ternaryWeight q i 0).trans (prod 0).symm)
  obtain ⟨z, D, hz, hr, red, diag, opp, border⟩ := h.gauge q g hg
  have diff (i j) : D i j - D i 0 - D 0 j + D 0 0 = 0 := by
    have b := border i 0 j 0
    rw [out i, inc j] at b
    apply mul_right_cancel₀ (mul_ne_zero (mul_ne_zero (hg 0) (A.rn (q 0)))
      (div_ne_zero (A.vn (q 0)) (hg 0)))
    linear_combination b
  obtain ⟨e, he, form⟩ := affine_form D diag opp diff
  refine ⟨e, z, he, hz, hr, fun i j => ?_⟩
  rw [← form i j]
  exact red i j

/-- Lift the inverses of the row weights to normalize the outgoing border. -/
theorem Good.ternaryOut (h : Good A) (q : Fin 3 ≃ I) :
    ∃ (e : ResidueField V) (z : Fin 3 → K), e^2 = -1 ∧
      (∀ i, z i ≠ 0) ∧ (∀ i, Reduces V (z i) (A.r (q i))⁻¹) ∧
      (∀ i j, Reduces V (z i * R.gram (A.label (q i)) (A.label (q j)) / z j)
        (Ternary.H e i j)) := by
  apply h.ternaryGauge q (fun i => (A.r (q i))⁻¹) (fun _ => inv_ne_zero (A.rn _))
  intro i
  rw [inv_mul_cancel₀ (A.rn _), inv_mul_cancel₀ (A.rn _)]

/-- Lift the column weights to normalize the incoming border. -/
theorem Good.ternaryIn (h : Good A) (q : Fin 3 ≃ I) :
    ∃ (e : ResidueField V) (z : Fin 3 → K), e^2 = -1 ∧
      (∀ i, z i ≠ 0) ∧ (∀ i, Reduces V (z i) (A.v (q i))) ∧
      (∀ i j, Reduces V (z i * R.gram (A.label (q i)) (A.label (q j)) / z j)
        (Ternary.H e i j)) := by
  apply h.ternaryGauge q (fun i => A.v (q i)) (fun _ => A.vn _)
  intro i
  simpa only [mul_comm] using A.ternaryWeight q i 0

end Sic4.PoleClass

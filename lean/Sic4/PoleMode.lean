import Sic4.PoleClass
import Sic4.PoleFourierForm

/-! A good three-label class can be normalized at either of its incident
borders. The diagonal changes lift to units of the valuation ring. -/

namespace Sic4.PoleClass

open IsLocalRing FourierTail

variable {K I : Type} [Field K] {V : ValuationSubring K}
    {R : Reciprocal K (1/5)} {δ : K} [Fintype I] {A : Part R V δ I}

private theorem lift_unit {u : ResidueField V} (hu : u ≠ 0) :
    ∃ z : K, z ≠ 0 ∧ Reduces V z u := by
  obtain ⟨x,hx⟩ := residue_surjective u
  refine ⟨x, ?_, x, rfl, hx⟩
  intro h
  have he : x = 0 := Subtype.ext h
  apply hu
  rw [← hx, he, map_zero]

theorem weights (A : Part R V δ I) (q : Fin 3 ≃ I) :
    (∀ i, A.r (q i) * A.v (q i) ≠ 0) ∧
    (∑ i, A.r (q i) * A.v (q i)) = 0 ∧
    (∑ i, (A.r (q i) * A.v (q i))^2) = 0 :=
  ⟨fun i => mul_ne_zero (A.rn (q i)) (A.vn (q i)),
    (Equiv.sum_comp q (fun i => A.r i * A.v i)).trans A.first,
    (Equiv.sum_comp q (fun i => (A.r i * A.v i)^2)).trans A.second⟩

/-- Under diagonal similarity the two border vectors receive mutually
reciprocal changes of scale. -/
theorem Good.gauge (h : Good A) (q : Fin 3 ≃ I)
    (g : Fin 3 → ResidueField V) (hg : ∀ i, g i ≠ 0) :
    ∃ (z : Fin 3 → K) (D : Fin 3 → Fin 3 → ResidueField V),
      (∀ i, z i ≠ 0) ∧ (∀ i, Reduces V (z i) (g i)) ∧
      (∀ i j, Reduces V (z i * R.gram (A.label (q i)) (A.label (q j)) / z j) (D i j)) ∧
      (∀ i, D i i = 1) ∧ (∀ i j, i ≠ j → D i j * D j i = 1/5) ∧
      (∀ i i' j j', D i j * (g i' * A.r (q i')) * (A.v (q j') / g j') -
        D i j' * (g i' * A.r (q i')) * (A.v (q j) / g j) -
        D i' j * (g i * A.r (q i)) * (A.v (q j') / g j') +
        D i' j' * (g i * A.r (q i)) * (A.v (q j) / g j) = 0) := by
  obtain ⟨_,H,red,diag,opp,border⟩ := h
  choose z hz hr using fun i => lift_unit (hg i)
  let D := fun i j => g i * H (q i) (q j) / g j
  refine ⟨z,D,hz,hr,fun i j => ((hr i).mul (red (q i) (q j))).div (hr j) (hg j),
    ?_,?_,?_⟩
  · intro i
    dsimp only [D]
    rw [diag, mul_one, div_self (hg i)]
  · intro i j hij
    dsimp only [D]
    rw [← opp (q i) (q j) (q.injective.ne hij)]
    field_simp [hg i, hg j]
  · intro i i' j j'
    dsimp only [D]
    simp only [div_eq_mul_inv]
    linear_combination
      (g i * g i' * (g j)⁻¹ * (g j')⁻¹) * border (q i) (q i') (q j) (q j')

variable [CharZero (ResidueField V)]

/-- Normalize the outgoing border to ones by lifting the inverses of
the row weights. The surviving column weights are the pointwise products. -/
theorem Good.outgoing (h : Good A) (q : Fin 3 ≃ I) :
    ∃ (e k : ResidueField V) (z : Fin 3 → K), e^2+e+1 = 0 ∧ 15*k*(1-k) = 4 ∧
      (∀ i, z i ≠ 0) ∧ (∀ i, Reduces V (z i) (A.r (q i))⁻¹) ∧
      (∀ i j, Reduces V (z i * R.gram (A.label (q i)) (A.label (q j)) / z j)
        (FourierKernel.H e k i j)) := by
  obtain ⟨hw,hs,hq⟩ := weights A q
  obtain ⟨z,D,hz,hr,red,diag,opp,border⟩ :=
    h.gauge q (fun i => (A.r (q i))⁻¹) (fun _ => inv_ne_zero (A.rn _))
  have hb (i i' j j') :
      D i j * (A.r (q j') * A.v (q j')) - D i j' * (A.r (q j) * A.v (q j)) -
      D i' j * (A.r (q j') * A.v (q j')) + D i' j' * (A.r (q j) * A.v (q j)) = 0 := by
    have H := border i i' j j'
    rw [inv_mul_cancel₀ (A.rn _), inv_mul_cancel₀ (A.rn _),
      div_inv_eq_mul, div_inv_eq_mul] at H
    linear_combination H
  obtain ⟨e,k,he,hk,eq⟩ := PoleFourierForm.column_form
    (w := fun i => A.r (q i) * A.v (q i)) (D := D) hw hs hq diag opp hb
  refine ⟨e,k,z,he,hk,hz,hr,fun i j => ?_⟩
  rw [← eq i j]
  exact red i j

/-- Normalize the incoming border to ones by lifting the column weights. -/
theorem Good.incoming (h : Good A) (q : Fin 3 ≃ I) :
    ∃ (e k : ResidueField V) (z : Fin 3 → K), e^2+e+1 = 0 ∧ 15*k*(1-k) = 4 ∧
      (∀ i, z i ≠ 0) ∧ (∀ i, Reduces V (z i) (A.v (q i))) ∧
      (∀ i j, Reduces V (z i * R.gram (A.label (q i)) (A.label (q j)) / z j)
        (FourierKernel.H e k i j)) := by
  obtain ⟨hw,hs,hq⟩ := weights A q
  obtain ⟨z,D,hz,hr,red,diag,opp,border⟩ :=
    h.gauge q (fun i => A.v (q i)) (fun _ => A.vn _)
  have hb (i i' j j') :
      D i j * (A.r (q i') * A.v (q i')) - D i j' * (A.r (q i') * A.v (q i')) -
      D i' j * (A.r (q i) * A.v (q i)) + D i' j' * (A.r (q i) * A.v (q i)) = 0 := by
    have H := border i i' j j'
    rw [div_self (A.vn _), div_self (A.vn _)] at H
    linear_combination H
  obtain ⟨e,k,he,hk,eq⟩ := PoleFourierForm.row_form
    (w := fun i => A.r (q i) * A.v (q i)) (D := D) hw hs hq diag opp hb
  refine ⟨e,k,z,he,hk,hz,hr,fun i j => ?_⟩
  rw [← eq i j]
  exact red i j

end Sic4.PoleClass

import Sic4.FourierRescale
import Sic4.PoleTwoDyads

/-! A rank-two block along a nonvanishing border. The diagonal and the
opposite products force an initially integral scale to be a unit. -/

namespace Sic4.PoleBorder

open FourierTail IsLocalRing Matrix

section Algebra
variable {I F : Type*} [Field F] {H : I → I → F} {r v : I → F}

/-- On the two labels of a nonzero entry the border relation would
force the reverse entry to be nonzero as well. -/
theorem hollow_eq_zero (hr : ∀ i, r i ≠ 0) (hv : ∀ j, v j ≠ 0)
    (diag : ∀ i, H i i = 0) (opp : ∀ i j, i ≠ j → H i j * H j i = 0)
    (border : ∀ i i' j j', H i j*r i'*v j' - H i j'*r i'*v j -
        H i' j*r i*v j' + H i' j'*r i*v j = 0) :
    H = 0 := by
  funext i j
  change H i j = 0
  by_cases hij : i = j
  · rw [hij, diag]
  by_contra hn
  have hrev : H j i = 0 := (mul_eq_zero.mp (opp i j hij)).resolve_left hn
  have hz := border i j j i
  rw [diag, diag, hrev] at hz
  have h : H i j * r j * v i = 0 := by simpa using hz
  exact mul_ne_zero (mul_ne_zero hn (hr j)) (hv i) h

/-- Fixing one index on both sides expresses the matrix as a sum of
two outer products. -/
theorem border_rank [Fintype I] [Nonempty I]
    (hr : ∀ i, r i ≠ 0) (hv : ∀ j, v j ≠ 0)
    (border : ∀ i i' j j', H i j*r i'*v j' - H i j'*r i'*v j -
        H i' j*r i*v j' + H i' j'*r i*v j = 0) :
    (Matrix.of H).rank ≤ 2 := by
  let p := Classical.arbitrary I
  let A : Matrix I Bool F := Matrix.of fun i b =>
    if b then H i p*r p - H p p*r i else r i
  let B : Matrix Bool I F := Matrix.of fun b j =>
    if b then v j/(r p*v p) else H p j*v p/(r p*v p)
  have he : Matrix.of H = A * B := by
    ext i j
    rw [Matrix.mul_apply, Fintype.sum_bool]
    simp only [A, B, Matrix.of_apply, Bool.false_eq_true, ↓reduceIte]
    rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
    apply (eq_div_iff (mul_ne_zero (hr p) (hv p))).mpr
    linear_combination border i p j p
  rw [he]
  exact (Matrix.rank_mul_le_left A B).trans (A.rank_le_card_width.trans (by simp))

end Algebra

variable {L I : Type} [Field L] {V : ValuationSubring L} [NeZero (5 : ResidueField V)]
    {G : I → I → L} {r v : I → ResidueField V} {t : L} {D : I → I → ResidueField V}

private theorem fifth (V : ValuationSubring L) [NeZero (5 : ResidueField V)] :
    Reduces V (1/5) (1/5) := by
  have five : Reduces V 5 5 := by simpa using reduces_nat V 5
  rw [one_div, one_div]
  exact five.inv (NeZero.ne _)

/-- A nonzero leading block cannot occur at a vanishing scale. -/
theorem scale_ne_zero (diag : ∀ i, G i i = 1)
    (opp : ∀ i j, i ≠ j → G i j * G j i = 1/5)
    (hr : ∀ i, r i ≠ 0) (hv : ∀ j, v j ≠ 0)
    {z : ResidueField V} (hz : Reduces V t z) (hne : D ≠ 0)
    (red : ∀ i j, Reduces V (t * G i j) (D i j))
    (border : ∀ i i' j j', D i j*r i'*v j' - D i j'*r i'*v j -
        D i' j*r i*v j' + D i' j'*r i*v j = 0) :
    z ≠ 0 := by
  rintro rfl
  apply hne
  refine hollow_eq_zero hr hv ?_ ?_ border
  · intro i
    apply (red i i).unique
    rwa [diag, mul_one]
  · intro i j hij
    apply ((red i j).mul (red j i)).unique
    rw [mul_mul_mul_comm, opp i j hij]
    simpa only [zero_mul] using (hz.mul hz).mul (fifth V)

/-- Remove the scale while preserving the border relation. The resulting
reciprocal matrix has rank at most two and hence at most three labels. -/
theorem unscale [NeZero (2 : ResidueField V)] [Fintype I] [Nonempty I]
    (diag : ∀ i, G i i = 1) (opp : ∀ i j, i ≠ j → G i j * G j i = 1/5)
    (hr : ∀ i, r i ≠ 0) (hv : ∀ j, v j ≠ 0)
    (ht : t ≠ 0) (htV : t ∈ V) (hne : D ≠ 0)
    (red : ∀ i j, Reduces V (t * G i j) (D i j))
    (border : ∀ i i' j j', D i j*r i'*v j' - D i j'*r i'*v j -
        D i' j*r i*v j' + D i' j'*r i*v j = 0) :
    ∃ H : I → I → ResidueField V, (∀ i j, Reduces V (G i j) (H i j)) ∧
      (∀ i, H i i = 1) ∧ (∀ i j, i ≠ j → H i j * H j i = 1/5) ∧
      (∀ i i' j j', H i j*r i'*v j' - H i j'*r i'*v j -
        H i' j*r i*v j' + H i' j'*r i*v j = 0) ∧ Fintype.card I ≤ 3 := by
  obtain ⟨z,hz⟩ := red_of_mem htV
  have hn := scale_ne_zero diag opp hr hv hz hne red border
  let H := fun i j => z⁻¹ * D i j
  have hred (i j) : Reduces V (G i j) (H i j) := by
    have e := (hz.inv hn).mul (red i j)
    rwa [← mul_assoc, inv_mul_cancel₀ ht, one_mul] at e
  have hd (i) : H i i = 1 := by
    apply (hred i i).unique
    rw [diag]
    exact ⟨1,rfl,map_one _⟩
  have ho (i j) (hij : i ≠ j) : H i j * H j i = 1/5 := by
    apply ((hred i j).mul (hred j i)).unique
    rw [opp i j hij]
    exact fifth V
  have hb (i i' j j') : H i j*r i'*v j' - H i j'*r i'*v j -
        H i' j*r i*v j' + H i' j'*r i*v j = 0 := by
    dsimp only [H]
    linear_combination z⁻¹ * border i i' j j'
  exact ⟨H,hred,hd,ho,hb,PoleTwoDyads.card_le_three (N := Matrix.of H)
    hd ho (border_rank hr hv hb)⟩

end Sic4.PoleBorder

import Sic4.PoleExtension
import Sic4.FourierPivot
import Sic4.FourierTail
import Mathlib.Algebra.CharP.Algebra

/-! Extending valuations and reducing integral reciprocal Grams
in residue characteristic three. -/

namespace Sic4.SIC
open Matrix IsLocalRing FourierTail

/-- An extension reflecting membership in the valuation ring is local,
so it induces an embedding of residue fields. -/
private theorem extension_local {K L : Type} [Field K] [Field L]
    {V : ValuationSubring K} {W : ValuationSubring L} (f : K →+* L) (g : V →+* W)
    (hg : ∀ x : V, (g x : L) = f x) (hm : ∀ x : K, f x ∈ W ↔ x ∈ V) :
    IsLocalHom g := by
  constructor
  intro x hx
  obtain ⟨y,hy⟩ := isUnit_iff_exists_inv.mp hx
  have eq : f (x : K) * (y : L) = 1 := by
    rw [← hg]
    exact congrArg Subtype.val hy
  have inv : f (x : K)⁻¹ = (y : L) := by
    rw [map_inv₀, inv_eq_of_mul_eq_one_right eq]
  have mem : (x : K)⁻¹ ∈ V := (hm _).mp (by rw [inv]; exact y.property)
  refine isUnit_iff_exists_inv.mpr ⟨⟨_,mem⟩, Subtype.ext ?_⟩
  apply f.injective
  change f ((x : K) * (x : K)⁻¹) = f 1
  rw [map_mul, inv, eq, map_one]

/-- For a fixed normalized row it suffices to exclude poles over
algebraically closed valued fields of the same residue characteristic. -/
theorem noPoleThree_of_closed {a : Label}
    (h : ∀ (K : Type) [Field K] [IsAlgClosed K] (V : ValuationSubring K)
      [CharP (ResidueField V) 3] (R : Reciprocal K (1/5)),
      (∀ i, R.gram a i = 1) → ∀ i j, R.gram i j ∈ V)
    {K : Type} [Field K] (V : ValuationSubring K) [CharP (ResidueField V) 3]
    (R : Reciprocal K (1/5)) (ha : ∀ i, R.gram a i = 1) : ∀ i j, R.gram i j ∈ V := by
  let f := algebraMap K (AlgebraicClosure K)
  obtain ⟨W,g,hg,hm⟩ := valuation_extension V f
  letI : IsLocalHom g := extension_local f g hg hm
  letI : CharP (ResidueField W) 3 :=
    charP_of_injective_ringHom (ResidueField.map g).injective 3
  obtain ⟨T,ht⟩ := reciprocal_extension R f
  have row (i : Label) : T.gram a i = 1 := by rw [ht, ha, map_one]
  intro i j
  apply (hm _).mp
  rw [← ht]
  exact h (AlgebraicClosure K) W T row i j

/-- Reducing the Gram entries suffices. No integrality assumption on
the initial four-dimensional factors is needed. -/
theorem reduce_three {K : Type} [Field K] (V : ValuationSubring K)
    [CharP (ResidueField V) 3] (R : Reciprocal K (1/5)) (intg : ∀ i j, R.gram i j ∈ V) :
    ∃ T : Reciprocal (ResidueField V) (1/5), ∀ i j, Reduces V (R.gram i j) (T.gram i j) := by
  let B : Matrix Label Label V := Matrix.of fun i j => ⟨_,intg i j⟩
  let A := B.map (residue V)
  have rank : A.rank ≤ 4 := (FourierPivot.residue_rank_le V B).trans_eq R.gram_rank
  have red (i j) : Reduces V (R.gram i j) (A i j) := ⟨B i j,rfl,rfl⟩
  have one : Reduces V 1 1 := ⟨1,rfl,map_one _⟩
  have five : Reduces V 5 5 := ⟨5,map_ofNat V.toSubring.subtype 5,map_ofNat _ 5⟩
  have h3 : (3 : ResidueField V) = 0 := by simpa using CharP.cast_eq_zero (ResidueField V) 3
  have nz : (5 : ResidueField V) ≠ 0 := by
    intro e
    apply (one_ne_zero : (1 : ResidueField V) ≠ 0)
    linear_combination 2 * h3 - e
  have diag (i) : A i i = 1 := by
    apply (red i i).unique
    rwa [Reciprocal.gram, R.unit]
  have opp (i j) (ne : i ≠ j) : A i j * A j i = 1/5 := by
    apply (eq_div_iff nz).mpr
    apply (((red i j).mul (red j i)).mul five).unique
    rw [Reciprocal.gram, Reciprocal.gram, R.angle i j ne, div_mul_cancel₀ _ R.five_ne_zero]
    exact one
  have ne : (1 : ResidueField V) / 5 ≠ 1 := by
    intro e
    have bad := (div_eq_iff nz).mp e
    apply (one_ne_zero : (1 : ResidueField V) ≠ 0)
    linear_combination -bad - h3
  obtain ⟨T,ht⟩ := Reciprocal.of_gram_rank_le A rank diag opp ne
  refine ⟨T,fun i j => ?_⟩
  change Reduces V (R.gram i j) (T.gramMatrix i j)
  rw [ht]
  exact red i j

/-- Every entrywise reduction in characteristic three retains rank four. -/
theorem reduced_gram_rank_four {K : Type} [Field K] (V : ValuationSubring K)
    [CharP (ResidueField V) 3] (R : Reciprocal K (1/5))
    (A : Matrix Label Label (ResidueField V)) (red : ∀ i j, Reduces V (R.gram i j) (A i j)) :
    A.rank = 4 := by
  obtain ⟨T,ht⟩ := reduce_three V R (fun i j => (red i j).mem)
  have eq : A = T.gramMatrix := by
    ext i j
    exact (red i j).unique (ht i j)
  rw [eq, T.gram_rank]

end Sic4.SIC

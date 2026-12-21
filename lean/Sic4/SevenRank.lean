import Sic4.SixResidual
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Data.Finset.Powerset

/-! Twenty complementary triples and at most eighteen residual vectors. -/
noncomputable section
namespace Sic4.Seven
open Finset Matrix

private theorem common_count (S T : SIC) : (S.common T).card = (T.common S).card := by
  choose q hq using fun i hi => (S.mem_common T i).mp hi
  refine Finset.card_bij q ?_ ?_ ?_
  · intro i hi
    exact (T.mem_common S _).mpr ⟨i, (hq i hi).symm⟩
  · intro i hi j hj eq
    exact S.independent.injective ((hq i hi).trans ((congrArg T.P eq).trans (hq j hj).symm))
  · intro j hj
    obtain ⟨i, e⟩ := (T.mem_common S j).mp hj
    have hi := (S.mem_common T i).mpr ⟨j, e.symm⟩
    exact ⟨i, hi, T.independent.injective ((hq i hi).symm.trans e.symm)⟩

/-- On indexing columns by complementary triples the matrix is diagonal.
Its factorization through the two residual lists forces a zero entry on
this diagonal. -/
theorem zero_column (S T : SIC) (h : 7 ≤ (S.common T).card)
    (B : Finset Label) (hb : B.card = 6)
    (g : Finset Label → Vec → ℂ) (d : Finset Label → Finset Label → ℂ)
    (hd : ∀ I J, d I J = (∑ i ∈ (S.common T)ᶜ, g I (S.v i) * star (g J (S.v i))) -
      ∑ i ∈ (T.common S)ᶜ, g I (T.v i) * star (g J (T.v i)))
    (off : ∀ I J, I ⊆ B → J ⊆ B → I.card = 3 → J.card = 3 →
      (I ∩ J).Nonempty → d I J = 0) :
    ∃ I J, I ⊆ B ∧ J ⊆ B ∧ I.card = 3 ∧ J.card = 3 ∧ Disjoint I J ∧ d I J = 0 := by
  classical
  let X := ↥(B.powersetCard 3)
  let Y := ↥((S.common T)ᶜ) ⊕ ↥((T.common S)ᶜ)
  have size : Fintype.card X = 20 := by
    dsimp only [X]
    rw [Fintype.card_coe, card_powersetCard, hb]
    rfl
  have cap : Fintype.card Y ≤ 18 := by
    dsimp only [Y]
    rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_coe, card_compl, card_compl,
      ← common_count S T, Fintype.card_fin]
    omega
  have inside (i : X) : i.val ⊆ B ∧ i.val.card = 3 := mem_powersetCard.mp i.property
  let other (i : X) := B \ i.val
  have outer (i : X) : other i ⊆ B ∧ (other i).card = 3 := by
    refine ⟨sdiff_subset, ?_⟩
    rw [show other i = B \ i.val by rfl, card_sdiff_of_subset (inside i).1, hb, (inside i).2]
  let U : Matrix X Y ℂ := Matrix.of fun i =>
    Sum.elim (fun t => g i.val (S.v t.val)) (fun t => -(g i.val (T.v t.val)))
  let V : Matrix Y X ℂ := Matrix.of fun t j =>
    Sum.elim (fun k => star (g (other j) (S.v k.val)))
      (fun k => star (g (other j) (T.v k.val))) t
  have entries (i j : X) : (U * V) i j = d i.val (other j) := by
    rw [Matrix.mul_apply, Fintype.sum_sum_type, hd]
    simp only [U, V, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, neg_mul, sum_neg_distrib,
      ← sub_eq_add_neg]
    rw [← sum_attach ((S.common T)ᶜ), ← sum_attach ((T.common S)ᶜ)]
    rfl
  let e (i : X) := d i.val (other i)
  have eq : U * V = Matrix.diagonal e := by
    ext i j
    rw [entries, diagonal_apply]
    by_cases ij : i = j
    · subst j
      rw [if_pos rfl]
    rw [if_neg ij]
    apply off _ _ (inside i).1 (outer j).1 (inside i).2 (outer j).2
    have nsub : ¬ i.val ⊆ j.val := by
      intro sub
      exact ij (Subtype.ext (eq_of_subset_of_card_le sub (by rw [(inside i).2, (inside j).2])))
    obtain ⟨t, ht, out⟩ := not_subset.mp nsub
    exact ⟨t, mem_inter.mpr ⟨ht, mem_sdiff.mpr ⟨(inside i).1 ht, out⟩⟩⟩
  have bound : (U * V).rank ≤ 18 :=
    (Matrix.rank_mul_le_left U V).trans (U.rank_le_card_width.trans cap)
  rw [eq, rank_diagonal] at bound
  have missing : ∃ i : X, e i = 0 := by
    by_contra! nz
    have le : Fintype.card X ≤ Fintype.card {i // e i ≠ 0} :=
      Fintype.card_le_of_injective (fun i => ⟨i, nz i⟩) fun _ _ he => congrArg Subtype.val he
    omega
  obtain ⟨i, hi⟩ := missing
  refine ⟨i.val, other i, (inside i).1, (outer i).1, (inside i).2, (outer i).2, ?_, hi⟩
  exact disjoint_left.mpr fun _ h₁ h₂ => (mem_sdiff.mp h₂).2 h₁

end Sic4.Seven

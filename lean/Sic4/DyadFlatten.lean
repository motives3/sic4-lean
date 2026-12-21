import Sic4.DyadTree

/-! Passing from a binary decomposition of dyads to its nonempty leaves. -/

namespace Sic4.DyadSplit
open Matrix Module
open scoped Classical

variable {ι F : Type} [Field F] [Fintype ι] {N : Matrix ι ι F} {S : Set ι}

omit [Fintype ι] in
/-- A leaf separated from the rest of its branch stays separated when a
second branch with disjoint span is added. -/
private theorem extend_leaf {H A B : Set ι} (sub : H ⊆ A)
    (leaf : Disjoint (space N H) (space N (A \ H)))
    (branches : Disjoint (space N A) (space N B)) :
    Disjoint (space N H) (space N ((A ∪ B) \ H)) := by
  rw [Set.union_diff_distrib, space_union]
  apply Submodule.disjoint_def.mpr
  intro x hx h
  obtain ⟨a,ha,b,hb,e⟩ := Submodule.mem_sup.mp h
  have ba : b ∈ space N A := by
    rw [← add_sub_cancel_left a b, e]
    exact (space N A).sub_mem (space_mono N sub hx) (space_mono N Set.diff_subset ha)
  have z : b = 0 :=
    Submodule.disjoint_def.mp branches b ba (space_mono N Set.diff_subset hb)
  rw [z, add_zero] at e
  exact Submodule.disjoint_def.mp leaf x hx (e ▸ ha)

/-- Every nonempty leaf satisfies the factor bound and splits off from
the span of all other labels. The leaves cover the original set exactly. -/
theorem Tree.flatten (t : Tree N S) (r : ∀ i, ∃ j, N i j ≠ 0) (c : ∀ j, ∃ i, N i j ≠ 0) :
    ∃ P : Finset (Set ι), (∀ H ∈ P, H.Nonempty ∧ Bound N H 1 ∧ H ⊆ S ∧
      Disjoint (space N H) (space N (S \ H))) ∧
      (∀ i ∈ S, ∃ H ∈ P, i ∈ H) ∧ (∑ H ∈ P, H.toFinset.card) = S.toFinset.card := by
  induction t with
  | @leaf H bound =>
    by_cases h : H.Nonempty
    · refine ⟨{H}, ?_, fun i hi => ⟨H, Finset.mem_singleton_self _, hi⟩, by simp⟩
      intro L hL
      obtain rfl := Finset.mem_singleton.mp hL
      exact ⟨h, bound, Set.Subset.rfl, by simp [space]⟩
    · rw [Set.not_nonempty_iff_eq_empty.mp h]
      exact ⟨∅, by simp⟩
  | @join A B _ _ d ihA ihB =>
    obtain ⟨P,hP,cP,sP⟩ := ihA
    obtain ⟨Q,hQ,cQ,sQ⟩ := ihB
    have ab := separate r c d
    have pq : Disjoint P Q := by
      refine Finset.disjoint_left.mpr fun H hp hq => ?_
      obtain ⟨i,hi⟩ := (hP H hp).1
      exact Set.disjoint_left.mp ab ((hP H hp).2.2.1 hi) ((hQ H hq).2.2.1 hi)
    refine ⟨P ∪ Q, ?_, ?_, ?_⟩
    · intro H h
      rcases Finset.mem_union.mp h with hp|hq
      · obtain ⟨e,b,s,l⟩ := hP H hp
        exact ⟨e,b,s.trans Set.subset_union_left,extend_leaf s l d⟩
      · obtain ⟨e,b,s,l⟩ := hQ H hq
        rw [Set.union_comm A B]
        exact ⟨e,b,s.trans Set.subset_union_left,extend_leaf s l d.symm⟩
    · intro i hi
      rcases hi with ha|hb
      · obtain ⟨H,hp,h⟩ := cP i ha
        exact ⟨H,Finset.mem_union_left _ hp,h⟩
      · obtain ⟨H,hq,h⟩ := cQ i hb
        exact ⟨H,Finset.mem_union_right _ hq,h⟩
    · rw [Finset.sum_union pq, sP, sQ, Set.toFinset_union,
        Finset.card_union_of_disjoint (Set.disjoint_toFinset.mpr ab)]

/-- Exact total size makes the surjection from labelled leaves to labels
injective, so even leaves in the same branch are disjoint. -/
private theorem cover_disjoint {P : Finset (Set ι)}
    (cover : ∀ i, ∃ H ∈ P, i ∈ H) (size : (∑ H ∈ P, H.toFinset.card) = Fintype.card ι) :
    ∀ U ∈ P, ∀ W ∈ P, U ≠ W → Disjoint U W := by
  let f : (Σ H : P, ↥(H.val)) → ι := fun z => z.2.val
  have surj : Function.Surjective f := by
    intro i
    obtain ⟨H,h,hi⟩ := cover i
    exact ⟨⟨⟨H,h⟩,⟨i,hi⟩⟩,rfl⟩
  have card : Fintype.card (Σ H : P, ↥(H.val)) = Fintype.card ι := by
    rw [Fintype.card_sigma]
    rw [← Finset.sum_attach] at size
    simpa only [Set.toFinset_card] using size
  have inj := ((Fintype.bijective_iff_surjective_and_card f).mpr ⟨surj,card⟩).1
  intro U hu W hw ne
  refine Set.disjoint_left.mpr fun i hi hj => ne ?_
  have eq := inj (a₁ := ⟨⟨U,hu⟩,⟨i,hi⟩⟩) (a₂ := ⟨⟨W,hw⟩,⟨i,hj⟩⟩) rfl
  exact congrArg (fun z => z.1.val) eq

/-- Starting with two nonempty branches gives a partition into proper
leaves, each of which splits off from its full complement. -/
theorem flatten_split (r : ∀ i, ∃ j, N i j ≠ 0) (c : ∀ j, ∃ i, N i j ≠ 0)
    {A B : Set ι} (tA : Tree N A) (tB : Tree N B) (a : A.Nonempty) (b : B.Nonempty)
    (all : A ∪ B = Set.univ) (sep : Disjoint (space N A) (space N B)) :
    ∃ P : Finset (Set ι), (∀ H ∈ P, H.Nonempty ∧ Bound N H 1 ∧ (Hᶜ : Set ι).Nonempty ∧
      Disjoint (space N H) (space N Hᶜ)) ∧ (∀ i, ∃ H ∈ P, i ∈ H) ∧
      (∑ H ∈ P, H.toFinset.card) = Fintype.card ι ∧
      (∀ U ∈ P, ∀ W ∈ P, U ≠ W → Disjoint U W) := by
  obtain ⟨P,hP,cP,sP⟩ := tA.flatten r c
  obtain ⟨Q,hQ,cQ,sQ⟩ := tB.flatten r c
  have ab := separate r c sep
  have pq : Disjoint P Q := by
    refine Finset.disjoint_left.mpr fun H hp hq => ?_
    obtain ⟨i,hi⟩ := (hP H hp).1
    exact Set.disjoint_left.mp ab ((hP H hp).2.2.1 hi) ((hQ H hq).2.2.1 hi)
  have cover (i : ι) : ∃ H ∈ P ∪ Q, i ∈ H := by
    have hi : i ∈ A ∪ B := all.symm ▸ Set.mem_univ i
    rcases hi with ha|hb
    · obtain ⟨H,hp,h⟩ := cP i ha
      exact ⟨H,Finset.mem_union_left _ hp,h⟩
    · obtain ⟨H,hq,h⟩ := cQ i hb
      exact ⟨H,Finset.mem_union_right _ hq,h⟩
  have size : (∑ H ∈ P ∪ Q, H.toFinset.card) = Fintype.card ι := by
    rw [Finset.sum_union pq, sP, sQ, ← Finset.card_union_of_disjoint
      (Set.disjoint_toFinset.mpr ab), ← Set.toFinset_union, ← Finset.card_univ]
    congr 1
    ext i
    simp only [Set.mem_toFinset, all, Set.mem_univ, Finset.mem_univ]
  refine ⟨P ∪ Q, ?_, cover, size, cover_disjoint cover size⟩
  intro H h
  rcases Finset.mem_union.mp h with hp|hq
  · obtain ⟨e,k,s,l⟩ := hP H hp
    obtain ⟨i,hi⟩ := b
    refine ⟨e,k,⟨i, fun h => Set.disjoint_left.mp ab (s h) hi⟩, ?_⟩
    simpa only [all, Set.diff_eq, Set.univ_inter] using extend_leaf s l sep
  · obtain ⟨e,k,s,l⟩ := hQ H hq
    obtain ⟨i,hi⟩ := a
    refine ⟨e,k,⟨i, fun h => Set.disjoint_left.mp ab hi (s h)⟩, ?_⟩
    simpa only [Set.union_comm B A, all, Set.diff_eq, Set.univ_inter] using extend_leaf s l sep.symm

end Sic4.DyadSplit

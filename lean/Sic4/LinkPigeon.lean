import Sic4.LinkCounts

/-! Three lists on thirteen labels cannot have pairwise distinct positions
for their unique entries equal to one. -/

namespace Sic4.Link

open Finset

variable {I : Type}

def counts (s : Finset I) (u : I → ℝ) : Prop :=
  (s.filter fun i => u i = 1).card = 1 ∧
  (s.filter fun i => u i = 0).card = 4

def goodPair (s : Finset I) (u v w : I → ℝ) : Prop :=
  (∑ i ∈ s, u i * v i) = 1 ∧
  (∀ i ∈ s, u i = g → v i = g → w i = 1) ∧
  (∀ i ∈ s, u i = 0 → v i = 0 → w i = 1)

private noncomputable def special (s : Finset I) (u : I → ℝ) : Finset I :=
  s.filter fun i => u i = 1 ∨ u i = 0

private lemma special_card {s : Finset I} {u : I → ℝ} (h : counts s u) :
    (special s u).card = 5 := by
  classical
  have dis : Disjoint (s.filter fun i => u i = 1) (s.filter fun i => u i = 0) := by
    refine disjoint_left.mpr fun i a b => ?_
    exact one_ne_zero ((mem_filter.mp a).2.symm.trans (mem_filter.mp b).2)
  unfold special
  rw [filter_or, card_union_of_disjoint dis, h.1, h.2]

private lemma forced {s : Finset I} {u v w : I → ℝ}
    (hw : counts s w) (pu : ∀ i ∈ s, palette (u i)) (pv : ∀ i ∈ s, palette (v i))
    (a : goodPair s u v w) (no : ∀ i ∈ s, u i = 1 → v i ≠ 1) :
    ∀ i ∈ s, w i = 1 → u i = g ∧ v i = g := by
  classical
  obtain ⟨j,hj,h⟩ := palette_pair s u v pu pv a.1
  rcases h with h|h
  · exact (no j hj h.1 h.2).elim
  obtain ⟨k,hk⟩ := card_eq_one.mp hw.1
  have eq (i : I) (hi : i ∈ s) (e : w i = 1) : i = k := by
    have mem : i ∈ s.filter (fun t => w t = 1) := mem_filter.mpr ⟨hi,e⟩
    rwa [hk,mem_singleton] at mem
  intro i hi e
  rw [(eq i hi e).trans (eq j hj (a.2.1 j hj h.1 h.2)).symm]
  exact h

private lemma separated {s : Finset I} {u v w : I → ℝ}
    (a : goodPair s u v w)
    (fu : ∀ i ∈ s, u i = 1 → v i = g ∧ w i = g)
    (fv : ∀ i ∈ s, v i = 1 → w i = g ∧ u i = g)
    (fw : ∀ i ∈ s, w i = 1 → u i = g ∧ v i = g) :
    Disjoint (special s u) (special s v) := by
  refine disjoint_left.mpr fun i hu hv => ?_
  obtain ⟨hi,ui⟩ := mem_filter.mp hu
  have vi := (mem_filter.mp hv).2
  rcases ui with u1|u0
  · rw [(fu i hi u1).1] at vi
    exact vi.elim g_lt_one.ne g_pos.ne'
  rcases vi with v1|v0
  · exact g_pos.ne' ((fv i hi v1).2.symm.trans u0)
  exact g_pos.ne' ((fw i hi (a.2.2 i hi u0 v0)).1.symm.trans u0)

theorem common_one (s : Finset I) (u v w : I → ℝ) (size : s.card = 13)
    (hu : counts s u) (hv : counts s v) (hw : counts s w)
    (pu : ∀ i ∈ s, palette (u i)) (pv : ∀ i ∈ s, palette (v i))
    (pw : ∀ i ∈ s, palette (w i))
    (a : goodPair s u v w) (b : goodPair s v w u) (c : goodPair s w u v) :
    ∃ i ∈ s, (u i = 1 ∧ v i = 1) ∨ (v i = 1 ∧ w i = 1) ∨
      (w i = 1 ∧ u i = 1) := by
  classical
  by_contra hn
  have fw := forced hw pu pv a (fun i hi x y => hn ⟨i,hi,Or.inl ⟨x,y⟩⟩)
  have fu := forced hu pv pw b (fun i hi x y => hn ⟨i,hi,Or.inr (Or.inl ⟨x,y⟩)⟩)
  have fv := forced hv pw pu c (fun i hi x y => hn ⟨i,hi,Or.inr (Or.inr ⟨x,y⟩)⟩)
  have uv := separated a fu fv fw
  have vw := separated b fv fw fu
  have wu := separated c fw fu fv
  have d : Disjoint (special s u ∪ special s v) (special s w) :=
    disjoint_union_left.mpr ⟨wu.symm,vw⟩
  have sub : special s u ∪ special s v ∪ special s w ⊆ s :=
    union_subset (union_subset (filter_subset _ _) (filter_subset _ _)) (filter_subset _ _)
  have h := card_le_card sub
  rw [card_union_of_disjoint d, card_union_of_disjoint uv, special_card hu,
      special_card hv, special_card hw, size] at h
  omega

end Sic4.Link

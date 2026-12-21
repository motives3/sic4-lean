import Sic4.TradeRank
import Sic4.Rigidity

/-! Common projectors constrain the support of every genuinely new line.
The relabeling in the conclusions uses equality of projectors, with no
choice of phase for their vector representatives. -/

noncomputable section
namespace Sic4.SIC
open Matrix
open scoped Matrix

variable (S T : SIC)

/-- Labels of the first SIC whose projectors occur in the second. -/
def common : Finset Label := by
  classical
  exact Finset.univ.filter fun i => ∃ j, S.P i = T.P j

theorem mem_common (i : Label) : i ∈ S.common T ↔ ∃ j, S.P i = T.P j := by
  classical
  simp [common]

private theorem trade_span_mono {s t : Finset Label} (sub : s ⊆ t) :
    Module.finrank ℂ (Submodule.span ℂ (S.v '' (↑s : Set Label))) ≤
      Module.finrank ℂ (Submodule.span ℂ (S.v '' (↑t : Set Label))) :=
  Submodule.finrank_mono (Submodule.span_mono (Set.image_mono (show (↑s : Set Label) ⊆ ↑t from sub)))

theorem trade_span_three (t : Finset Label) (ht : 3 ≤ t.card) :
    3 ≤ Module.finrank ℂ (Submodule.span ℂ (S.v '' (↑t : Set Label))) := by
  have card : Fintype.card (Fin 3) ≤ Fintype.card t := by
    rw [Fintype.card_fin, Fintype.card_coe]
    exact ht
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le card
  let a : Fin 3 → Label := fun i => (e i).val
  have ha : Function.Injective a := Subtype.val_injective.comp e.injective
  have eq : Module.finrank ℂ (Submodule.span ℂ (Set.range (S.v ∘ a))) = 3 :=
    (linearIndependent_iff_card_eq_finrank_span.mp (S.independent_three a ha)).symm.trans
      (Fintype.card_fin 3)
  rw [← eq]
  apply Submodule.finrank_mono
  apply Submodule.span_mono
  rintro _ ⟨i, rfl⟩
  exact ⟨a i, (e i).property, rfl⟩

private theorem trade_not_two (j x y : Label) (hxy : x ≠ y) (a b : ℂ)
    (ha : a ≠ 0) (hb : b ≠ 0) (eq : T.P j = a • S.P x + b • S.P y) : False := by
  have tr := T.tr_P j
  have sq : (T.P j * T.P j).trace = 1 := by rw [T.P_idem, T.tr_P]
  rw [eq, trace_add, trace_smul, trace_smul, S.tr_P, S.tr_P,
    smul_eq_mul, smul_eq_mul, mul_one, mul_one] at tr
  rw [eq] at sq
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, S.P_idem,
    trace_add, trace_smul, S.tr_P, S.tr_pair, if_neg hxy, if_neg (Ne.symm hxy),
    smul_eq_mul] at sq
  apply mul_ne_zero ha hb
  linear_combination 5/8 * (a + b + 1) * tr - 5/8 * sq

private theorem trade_at_least_three (j : Label) (h : ∀ i, S.P i ≠ T.P j)
    (t : Finset Label) (c : Label → ℂ) (hc : ∀ i ∈ t, c i ≠ 0)
    (hx : T.P j = ∑ i ∈ t, c i • S.P i) : 3 ≤ t.card := by
  by_contra! hlt
  have e : t.card = 0 ∨ t.card = 1 ∨ t.card = 2 := by omega
  have tr := T.tr_P j
  rcases e with q | q | q
  · rw [Finset.card_eq_zero.mp q, Finset.sum_empty] at hx
    rw [hx, trace_zero] at tr
    exact zero_ne_one tr
  · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp q
    rw [Finset.sum_singleton] at hx
    rw [hx, trace_smul, S.tr_P, smul_eq_mul, mul_one] at tr
    exact h i (by rw [hx, tr, one_smul])
  · obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp q
    rw [Finset.sum_pair hxy] at hx
    exact S.trade_not_two T j x y hxy _ _ (hc x (by simp)) (hc y (by simp)) hx

/-- A new projector must use at least five of the missing projectors.
The sharper bound depends on the span dimension of its actual support. -/
theorem trade_support (j : Label) (h : ∀ i, S.P i ≠ T.P j) :
    ∃ t : Finset Label, t ⊆ (S.common T)ᶜ ∧ 5 ≤ t.card ∧
      2 * Module.finrank ℂ (Submodule.span ℂ (S.v '' (↑t : Set Label))) ≤ 1 + t.card := by
  classical
  let c (i : Label) := (5 * (T.P j * S.P i).trace - (T.P j).trace) / 4
  let t := Finset.univ.filter fun i => c i ≠ 0
  have hc : ∀ i ∈ t, c i ≠ 0 := fun _ hi => (Finset.mem_filter.mp hi).2
  have hx : T.P j = ∑ i ∈ t, c i • S.P i := by
    refine (S.coordinates _).symm.trans ?_
    symm
    refine Finset.sum_subset (Finset.subset_univ t) ?_
    intro i hi hn
    have hz : c i = 0 := by
      by_contra ne
      exact hn (Finset.mem_filter.mpr ⟨hi, ne⟩)
    change c i • S.P i = 0
    rw [hz, zero_smul]
  have sub : t ⊆ (S.common T)ᶜ := by
    intro i hi
    apply Finset.mem_compl.mpr
    intro hm
    obtain ⟨k, hk⟩ := (S.mem_common T i).mp hm
    have hjk : j ≠ k := fun he => h i (he.symm ▸ hk)
    apply hc i hi
    unfold c
    rw [hk, T.tr_pair, if_neg hjk, T.tr_P]
    norm_num
  have r : (T.P j).rank ≤ 1 := rank_vecMulVec_le _ _
  have bound := (S.trade_rank t c hc _ hx).trans (Nat.add_le_add_right r t.card)
  have low := S.trade_span_three t (S.trade_at_least_three T j h t c hc hx)
  exact ⟨t, sub, by omega, bound⟩

private theorem relabel (h : ∀ j, ∃ i, S.P i = T.P j) :
    ∃ σ : Equiv.Perm Label, ∀ i, S.P i = T.P (σ i) := by
  choose f hf using h
  have hi : Function.Injective f := by
    intro i j e
    apply T.independent.injective
    rw [← hf i, ← hf j, e]
  let e := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hi)
  refine ⟨e.symm, fun i => ?_⟩
  exact (congrArg S.P (e.apply_symm_apply i).symm).trans (hf (e.symm i))

theorem twelve_common (h : 12 ≤ (S.common T).card) :
    ∃ σ : Equiv.Perm Label, ∀ i, S.P i = T.P (σ i) := by
  apply S.relabel T
  intro j
  by_contra! hj
  obtain ⟨t, sub, low, _⟩ := S.trade_support T j hj
  have high := Finset.card_le_card sub
  rw [Finset.card_compl, Fintype.card_fin] at high
  omega

theorem ten_common (h : 10 ≤ (S.common T).card)
    (hspan : ∀ s : Finset Label, s ⊆ (S.common T)ᶜ → s.card = 5 →
      Module.finrank ℂ (Submodule.span ℂ (S.v '' (↑s : Set Label))) = 4) :
    ∃ σ : Equiv.Perm Label, ∀ i, S.P i = T.P (σ i) := by
  apply S.relabel T
  intro j
  by_contra! hj
  obtain ⟨t, sub, low, bound⟩ := S.trade_support T j hj
  obtain ⟨s, st, hs⟩ := Finset.exists_subset_card_eq low
  have mono := S.trade_span_mono st
  rw [hspan s (Finset.Subset.trans st sub) hs] at mono
  have high := Finset.card_le_card sub
  rw [Finset.card_compl, Fintype.card_fin] at high
  omega

end Sic4.SIC

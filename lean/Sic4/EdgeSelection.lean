import Sic4.RawPhaseField

/-! Finite selection of raw triples on an edge. A field embedding
acting by signs fixes a minimal zero sum as soon as it fixes one term. -/
noncomputable section
namespace Sic4.SIC
open Finset
open scoped Classical

namespace EdgeSelection
variable (f : Label → ℂ)

def acts (σ : ℂ →+* ℂ) : Prop :=
  ∀ i, σ (f i) = f i ∨ σ (f i) = -f i

private theorem changed (σ : ℂ →+* ℂ) (h : acts f σ) (s : Finset Label)
    (fix : σ (∑ i ∈ s, f i) = ∑ i ∈ s, f i) :
    (∑ i ∈ s.filter (fun i => σ (f i) ≠ f i), f i) = 0 := by
  apply mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0)
  rw [mul_zero,show (0 : ℂ) = (∑ i ∈ s, f i) - σ (∑ i ∈ s, f i) by rw [fix,sub_self]]
  rw [map_sum,← sum_sub_distrib,sum_filter,mul_sum]
  apply sum_congr rfl
  intro i _
  split
  · next n => rw [(h i).resolve_left n]; ring
  · next e => rw [not_ne_iff.mp e]; ring

/-- If a distinguished term can move, the selection can be required
to include that term. All estimates count indexed terms. -/
theorem select (s : Finset Label) (z : Label) (nz : ∀ i, f i ≠ 0)
    (sm : (∑ i ∈ s, f i) = 2/5)
    (low : ∀ t ⊆ s, (∑ i ∈ t, f i) = 2/5 → 5 ≤ t.card) :
    ∃ B ⊆ s, 2 * B.card + 5 ≤ s.card ∧
      (∀ σ, acts f σ → (∀ i ∈ B, σ (f i) = f i) → ∀ i ∈ s, σ (f i) = f i) ∧
      (z ∈ s → (∃ σ, acts f σ ∧ σ (f z) ≠ f z) → z ∈ B) := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    let moves (i : Label) := ∃ σ, acts f σ ∧ σ (f i) ≠ f i
    by_cases active : ∃ i ∈ s, moves i
    · obtain ⟨j,hj,mj,pick⟩ : ∃ j ∈ s, moves j ∧ (z ∈ s → moves z → z = j) := by
        by_cases hit : z ∈ s ∧ moves z
        · exact ⟨z,hit.1,hit.2,fun _ _ => rfl⟩
        obtain ⟨j,hj,mj⟩ := active
        exact ⟨j,hj,mj,fun a b => (hit ⟨a,b⟩).elim⟩
      obtain ⟨σ,hs,ns⟩ := mj
      let sets : Set (Finset Label) := {u | u ⊆ s ∧ j ∈ u ∧ (∑ i ∈ u, f i) = 0}
      have ex : sets.Nonempty :=
        ⟨s.filter (fun i => σ (f i) ≠ f i),filter_subset _ _,mem_filter.mpr ⟨hj,ns⟩,
          changed f σ hs s (by rw [sm,map_div₀,map_ofNat,map_ofNat])⟩
      obtain ⟨u,⟨us,ju,zero⟩,minimal⟩ := (Set.toFinite sets).exists_minimal ex
      have count : 2 ≤ u.card := by
        have pos := card_pos.mpr (show u.Nonempty from ⟨j,ju⟩)
        by_contra! h
        obtain ⟨k,rfl⟩ := card_eq_one.mp (show u.card = 1 by omega)
        rw [sum_singleton] at zero
        exact nz _ zero
      have fixed (τ : ℂ →+* ℂ) (ht : acts f τ) (fj : τ (f j) = f j) :
          ∀ i ∈ u, τ (f i) = f i := by
        let v := u.filter fun i => τ (f i) ≠ f i
        have zv : ∑ i ∈ v, f i = 0 := changed f τ ht u (by rw [zero,map_zero])
        have sub : u \ v ∈ sets := by
          refine ⟨Subset.trans sdiff_subset us,mem_sdiff.mpr ⟨ju,?_⟩,?_⟩
          · exact fun h => (mem_filter.mp h).2 fj
          rw [sum_sdiff_eq_sub (show v ⊆ u from filter_subset _ _),zero,zv,sub_zero]
        have all : u ⊆ u \ v := minimal sub sdiff_subset
        intro i hi
        by_contra n
        exact (mem_sdiff.mp (all hi)).2 (mem_filter.mpr ⟨hi,n⟩)
      have ss : s \ u ⊂ s :=
        ⟨sdiff_subset,fun h => (mem_sdiff.mp (h hj)).2 ju⟩
      obtain ⟨B,hB,sz,ctrl,_⟩ := ih (s \ u) ss (by rw [sum_sdiff_eq_sub us,sm,zero,sub_zero])
        (fun t sub => low t (Subset.trans sub sdiff_subset))
      have sub : B ⊆ s := Subset.trans hB sdiff_subset
      refine ⟨insert j B,insert_subset hj sub,?_,?_,?_⟩
      · have card := card_insert_le j B
        rw [card_sdiff_of_subset us] at sz
        omega
      · intro τ ht fix i hi
        by_cases c : i ∈ u
        · exact fixed τ ht (fix j (mem_insert_self _ _)) i c
        exact ctrl τ ht (fun k hk => fix k (mem_insert_of_mem hk)) i (mem_sdiff.mpr ⟨hi,c⟩)
      · intro hz h
        rw [pick hz h]
        exact mem_insert_self _ _
    · refine ⟨∅,empty_subset _,by simpa using low s (Subset.refl _) sm,?_,?_⟩
      · intro σ h _ i hi
        by_contra n
        exact active ⟨i,hi,σ,h,n⟩
      · exact fun hz h => (active ⟨z,hz,h⟩).elim

end EdgeSelection
end Sic4.SIC

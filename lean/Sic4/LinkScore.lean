import Sic4.LinkBlock
import Sic4.LinkEnergy
import Sic4.LinkWalsh

/-! A scalar test expressed entirely in real triple products. -/
noncomputable section
namespace Sic4.Link
open Finset

def weight (S : SIC) (a b : Label) : ℝ := 7 * Real.sqrt 5 - 12 - cubic S a b

def energy (S : SIC) : ℝ := residual S (weight S)

theorem weight_transfer {S T : SIC} {σ : Equiv.Perm Label} (h : S.EquivalentVia T σ)
    (a b : Label) : weight S a b = weight T (σ a) (σ b) := by
  unfold weight cubic
  apply congrArg (fun z : ℝ => 7 * Real.sqrt 5 - 12 - z)
  refine sum_bij' (fun k _ => σ k) (fun k _ => σ.symm k) ?_ ?_ ?_ ?_ ?_
  · intro k hk
    simpa [away] using hk
  · intro k hk
    simp [away] at hk ⊢
    exact ⟨fun e => hk.1 (by rw [← e]; simp), fun e => hk.2 (by rw [← e]; simp)⟩
  · intro k _
    exact σ.symm_apply_apply k
  · intro k _
    exact σ.apply_symm_apply k
  · intro k _
    rw [transfer h]

theorem weight_standard (a b : Label) (ab : a ≠ b) :
    weight standard a b =
      if (Walsh.decode a).1 = (Walsh.decode b).1 then 3 * (Real.sqrt 5 - 2) else 0 := by
  rw [weight,cubic_standard a b ab]
  split <;> ring

private theorem seed_count : ∀ a : Label,
    ((univ.erase a).filter (fun b => (Walsh.decode a).1 = (Walsh.decode b).1)).card = 3 := by
  decide +kernel

theorem standard_sum (a : Label) : (∑ b ∈ univ.erase a, weight standard a b) = total := by
  calc
    _ = ∑ b ∈ univ.erase a, if (Walsh.decode a).1 = (Walsh.decode b).1
        then 3 * (Real.sqrt 5 - 2) else 0 :=
      sum_congr rfl fun b hb => weight_standard a b (mem_erase.mp hb).1.symm
    _ = total := by
      rw [← sum_filter,sum_const,seed_count,nsmul_eq_mul,total]
      push_cast
      ring

theorem row_identity {S : SIC} (h : S.IsStandard) (a : Label) :
    (∑ b ∈ univ.erase a, weight S a b) = total := by
  obtain ⟨σ,e⟩ := h
  rw [← standard_sum (σ a)]
  refine sum_bij' (fun k _ => σ k) (fun k _ => σ.symm k) ?_ ?_ ?_ ?_ ?_
  · intro k hk
    simpa using hk
  · intro k hk
    simp at hk ⊢
    exact fun e => hk (by rw [← e]; simp)
  · intro k _
    exact σ.symm_apply_apply k
  · intro k _
    exact σ.apply_symm_apply k
  · intro k _
    exact weight_transfer e a k

private theorem hit_standard (a b k : Label) (ab : a ≠ b) (ak : a ≠ k) (bk : b ≠ k) :
    cut (x standard a b k) = 0 ∨
      (weight standard a b = 0 ∧ weight standard b k = 0) ∨
      (x standard a b k = 1 ∧ weight standard a b = weight standard b k) := by
  rw [weight_standard a b ab,weight_standard b k bk]
  by_cases u : (Walsh.decode a).1 = (Walsh.decode b).1
  · have t := standard_block a b k ab ak bk u
    by_cases v : (Walsh.decode b).1 = (Walsh.decode k).1
    · rw [if_pos v] at t
      exact Or.inr (Or.inr ⟨t,by rw [if_pos u,if_pos v]⟩)
    · exact Or.inl (by rwa [if_neg v] at t)
  by_cases v : (Walsh.decode b).1 = (Walsh.decode k).1
  · have t := standard_block k b a bk.symm ak.symm ab.symm v.symm
    rw [if_neg (Ne.symm u),x_swap_left,x_cyclic standard b k a,x_swap_left standard k a b,
      x_swap standard a k b] at t
    exact Or.inl t
  exact Or.inr (Or.inl ⟨if_neg u,if_neg v⟩)

theorem energy_nonneg (S : SIC) : 0 ≤ energy S := residual_nonneg S _

/-- This equivalence has no auxiliary geometric hypotheses. -/
theorem energy_iff (S : SIC) : energy S = 0 ↔ S.IsStandard := by
  refine ⟨residual_zero S _,fun h => residual_of_rows S _ (row_identity h) ?_⟩
  obtain ⟨σ,e⟩ := h
  intro a b k ab ak bk
  rw [transfer e,weight_transfer e,weight_transfer e]
  exact hit_standard _ _ _ (σ.injective.ne ab) (σ.injective.ne ak) (σ.injective.ne bk)

theorem positive_iff (S : SIC) : 0 < energy S ↔ ¬ S.IsStandard := by
  rw [← energy_iff]
  exact ⟨fun h => h.ne', fun h => lt_of_le_of_ne (energy_nonneg S) (Ne.symm h)⟩

end Sic4.Link

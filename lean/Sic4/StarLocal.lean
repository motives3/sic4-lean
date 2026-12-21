import Sic4.StarQuartet
import Sic4.StarWeight

/-! Localizing the edge energy at the middle label of each ordered triple. -/
noncomputable section
namespace Sic4.Link
open Finset

def localEnergy (S : SIC) (a : Label) : ℝ :=
  ((∑ b ∈ univ.erase a, weight S a b) - total)^2 +
    ∑ b ∈ univ.erase a, ∑ k ∈ away a b,
      penalty (x S a b k) (weight S a b) (weight S a k)

variable {S : SIC} {a b k : Label}

private theorem hit {t p q : ℝ} (le : t ≤ 1) (zero : penalty t p q = 0)
    (live : p ≠ 0) : cut t = 0 ∨ (t = 1 ∧ q ≠ 0) := by
  rcases mul_eq_zero.mp zero with h|h
  · exact Or.inl (sq_eq_zero_iff.mp h)
  obtain ⟨eq,u⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _)
    (mul_nonneg (sub_nonneg.mpr le) (sq_nonneg p))).mp h
  have pq := sub_eq_zero.mp (sq_eq_zero_iff.mp eq)
  have ht := sub_eq_zero.mp ((mul_eq_zero.mp u).resolve_right (pow_ne_zero _ live))
  exact Or.inr ⟨ht.symm,pq ▸ live⟩

private theorem term (S : SIC) (a b : Label) (hb : b ∈ univ.erase a)
    (k : Label) (hk : k ∈ away a b) : x S a b k ≤ 1 := by
  obtain ⟨kb,ka⟩ : k ≠ b ∧ k ≠ a := by simpa [away] using hk
  exact below_one S a b k (mem_erase.mp hb).1.symm ka.symm kb.symm

theorem local_nonnegative (S : SIC) (a : Label) : 0 ≤ localEnergy S a :=
  add_nonneg (sq_nonneg _) (sum_nonneg fun b hb => sum_nonneg fun k hk =>
    penalty_nonneg _ _ (term S a b hb k hk))

theorem local_zero (h : localEnergy S a = 0) : S.IsStandard := by
  obtain ⟨r,z⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _)
    (sum_nonneg fun i hi => sum_nonneg fun k hk =>
      penalty_nonneg (weight S a i) (weight S a k) (term S a i hi k hk))).mp h
  have apply_hit (b : Label) (hb : b ∈ univ.erase a) (live : weight S a b ≠ 0)
      (k : Label) (hk : k ∈ away a b) :
      cut (x S a b k) = 0 ∨ (x S a b k = 1 ∧ weight S a k ≠ 0) := by
    have row := (sum_eq_zero_iff_of_nonneg (fun i hi => sum_nonneg fun j hj =>
      penalty_nonneg (weight S a i) (weight S a j) (term S a i hi j hj))).mp z b hb
    exact hit (term S a b hb k hk) ((sum_eq_zero_iff_of_nonneg (fun j hj =>
      penalty_nonneg _ _ (term S a b hb j hj))).mp row k hk) live
  have ok (b : Label) (ab : a ≠ b) (live : weight S a b ≠ 0) : allowed S a b := by
    intro k hk
    rcases apply_hit b (by simp [ab.symm]) live k hk with u|⟨u,_⟩
    · exact Or.inr ((cut_zero _).mp u)
    · exact Or.inl u
  refine star_quartet (a := a) (S := S)
    (fun _ hb => (mem_erase.mp (mem_filter.mp hb).1).1.symm)
    (card_three ok (sub_eq_zero.mp (sq_eq_zero_iff.mp r)))
    (fun b hb => ok b (mem_erase.mp (mem_filter.mp hb).1).1.symm (mem_filter.mp hb).2) ?_
  intro b hb k hk one
  obtain ⟨m,nz⟩ := mem_filter.mp hb
  have e := (apply_hit b m nz k hk).resolve_left (by rw [one]; exact cut_one)
  exact mem_filter.mpr ⟨(mem_erase.mp hk).2,e.2⟩

theorem local_iff (S : SIC) (a : Label) : localEnergy S a = 0 ↔ S.IsStandard := by
  refine ⟨local_zero,fun h => ?_⟩
  rw [localEnergy,row_identity h,sub_self,zero_pow (by decide : 2 ≠ 0),zero_add]
  refine sum_eq_zero fun b hb => sum_eq_zero fun k hk => ?_
  obtain ⟨σ,e⟩ := h
  obtain ⟨kb,ka⟩ : k ≠ b ∧ k ≠ a := by simpa [away] using hk
  have ab := σ.injective.ne (mem_erase.mp hb).1.symm
  have ak := σ.injective.ne ka.symm
  have bk := σ.injective.ne kb.symm
  rw [transfer e,weight_transfer e,weight_transfer e,weight_standard _ _ ab,
    weight_standard _ _ ak]
  by_cases u : (Walsh.decode (σ a)).1 = (Walsh.decode (σ b)).1
  · have t := standard_block _ _ _ ab ak bk u
    by_cases v : (Walsh.decode (σ a)).1 = (Walsh.decode (σ k)).1
    · rw [if_pos (u.symm.trans v)] at t
      simp [penalty,t,u,u.symm.trans v]
    · rw [if_neg (fun w => v (u.trans w))] at t
      simp [penalty,t]
  by_cases v : (Walsh.decode (σ a)).1 = (Walsh.decode (σ k)).1
  · have t := standard_block _ _ _ ak ab bk.symm v
    rw [if_neg (fun w => u (v.trans w)),x_swap] at t
    simp [penalty,t]
  simp [penalty,u,v]

end Sic4.Link

import Sic4.GroupAction

/-! A transversal for the five moving orbits of a permutation of cycle type 1,3,3,3,3,3. -/

noncomputable section
namespace Sic4

open Finset

/-- Pick the least label in each moving orbit. -/
def thirdReps (σ : Equiv.Perm Label) : Finset Label :=
  univ.filter fun i => i < σ i ∧ i < σ (σ i)

variable (σ : Equiv.Perm Label) (ho : orderOf σ = 3) (a : Label) (hf : fixed σ = {a})

private theorem fix_iff (hf : fixed σ = {a}) (i : Label) : σ i = i ↔ i = a := by
  have hh : i ∈ fixed σ ↔ i = a := by rw [hf, Finset.mem_singleton]
  simpa [fixed] using hh

include ho hf in
/-- Each moving orbit contains exactly one representative, and the fixed point has none. -/
theorem third_partition_exact (i : Label) :
    (if i ∈ thirdReps σ then (1 : ℕ) else 0) +
    (if σ i ∈ thirdReps σ then 1 else 0) +
    (if σ (σ i) ∈ thirdReps σ then 1 else 0) = if i = a then 0 else 1 := by
  have cub (j : Label) : σ (σ (σ j)) = j := by
    have h := pow_orderOf_eq_one σ
    rw [ho] at h
    change (σ ^ 3) j = j
    rw [h]
    rfl
  by_cases he : i = a
  · subst i
    simp [thirdReps, (fix_iff σ a hf a).mpr rfl]
  have h1 : σ i ≠ i := mt (fix_iff σ a hf i).mp he
  have h2 : σ (σ i) ≠ σ i := fun h => h1 (σ.injective h)
  have h3 : σ (σ i) ≠ i := by
    intro e
    have hy := congrArg σ e
    rw [cub] at hy
    exact h1 hy.symm
  simp only [thirdReps, mem_filter, mem_univ, true_and, cub, if_neg he]
  unfold Label at *
  split_ifs <;> omega

include ho hf in
theorem third_sum (f : Label → ℂ) (h : ∀ i, f (σ i) = f i) :
    (∑ i, f i) = f a + 3 * ∑ i ∈ thirdReps σ, f i := by
  let g (i : Label) := if i ∈ thirdReps σ then f i else 0
  have hs (i : Label) :
      g i + g (σ i) + g (σ (σ i)) = f i - (if i = a then f i else 0) := by
    have scalar (p : Prop) [Decidable p] :
        ((↑(if p then 1 else 0 : ℕ) : ℂ) * f i) = if p then f i else 0 := by
      split <;> simp
    have cnt := congrArg (fun n : ℕ => (n : ℂ) * f i) (third_partition_exact σ ho a hf i)
    simp only [Nat.cast_add, add_mul, scalar] at cnt
    dsimp [g]
    rw [h (σ i), h i, cnt]
    split <;> simp
  have hsum := congrArg (fun u : Label → ℂ => ∑ i, u i) (funext hs)
  simp only [sum_add_distrib, sum_sub_distrib, sum_ite_eq', mem_univ, if_true] at hsum
  rw [Equiv.sum_comp σ (fun i => g (σ i)), Equiv.sum_comp σ g] at hsum
  have hg : (∑ i, g i) = ∑ i ∈ thirdReps σ, f i := by
    dsimp [g]
    rw [← Finset.sum_filter]
    simp
  rw [hg] at hsum
  linear_combination -hsum

include ho hf in
theorem third_partition :
    ∃ t : Finset Label, t.card = 5 ∧ a ∉ t ∧
      (∀ f : Label → ℂ, (∀ i, f (σ i) = f i) → (∑ i, f i) = f a + 3 * ∑ i ∈ t, f i) := by
  refine ⟨thirdReps σ, ?_, ?_, third_sum σ ho a hf⟩
  · have hc := third_sum σ ho a hf (fun _ => 1) (fun _ => rfl)
    norm_num [Label] at hc
    have ht : ((thirdReps σ).card : ℂ) = 5 := by linear_combination -hc / 3
    exact_mod_cast ht
  · simp [thirdReps, (fix_iff σ a hf a).mpr rfl]

end Sic4

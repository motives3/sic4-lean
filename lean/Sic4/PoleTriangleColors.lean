import Sic4.PoleThreeBlocks

/-!
Coloring an oriented support from a directed triangle. The only assumption
on the residual after pivoting is the vanishing of its two-by-two minors.
-/

namespace Sic4.PolePartition

variable {ι 𝕜 : Type} [Field 𝕜] {N : Matrix ι ι 𝕜}

/-- In the absence of a quadrangle, the triangle fixes a cyclic coloring
on all active vertices, including those incident to residual entries. -/
theorem colors_of_residual
    (oriented : ∀ ⦃i j⦄, N i j ≠ 0 → N j i = 0)
    (row : ∀ i, ∃ j, N i j ≠ 0) (col : ∀ j, ∃ i, N i j ≠ 0)
    (nq : ¬PoleCycles.Quadrangle N) (t : Fin 3 → ι)
    (arc : ∀ i, N (t i) (t (i+1)) ≠ 0)
    (R : ι → ι → 𝕜)
    (expansion : ∀ x y, N x y =
      (∑ i : Fin 3, (N x (t (i+1)) / N (t i) (t (i+1))) * N (t i) y) + R x y)
    (flat : ∀ x y z w, R x y * R z w = R x w * R z y) :
    ∃ f : ι → Fin 3, (∀ i, f (t i) = i) ∧ ∀ ⦃x y⦄, N x y ≠ 0 → f y = f x + 1 := by
  classical
  have close (i : Fin 3) : N (t (i+1+1)) (t i) ≠ 0 := by
    have cyc : ∀ k : Fin 3, k+1+1+1 = k := by decide
    simpa only [cyc] using arc (i+1+1)
  -- A vertex reached from t i can only return to t (i+1+1).
  have step {x : ι} {i j : Fin 3} (b : N (t i) x ≠ 0) (a : N x (t (j+1)) ≠ 0) :
      j = i+1 := by
    rcases (show ∀ i j : Fin 3, j = i+1 ∨ j+1 = i ∨ j = i by decide) i j with h|h|h
    · exact h
    · rw [h] at a
      exact (a (oriented b)).elim
    · subst j
      exact (nq ⟨t i,x,t (i+1),t (i+1+1),b,a,arc _,close i⟩).elim
  have parts {x y : ι} (h : N x y ≠ R x y) :
      ∃ i, N x (t (i+1)) ≠ 0 ∧ N (t i) y ≠ 0 := by
    by_contra hn
    apply h
    rw [expansion x y, add_eq_right]
    apply Finset.sum_eq_zero
    intro i _
    by_cases a : N x (t (i+1)) = 0
    · rw [a, zero_div, zero_mul]
    have b : N (t i) y = 0 := by
      by_contra hb
      exact hn ⟨i,a,hb⟩
    rw [b, mul_zero]
  -- Residual entries cannot be concatenated.
  have diag (x) : R x x = 0 := by
    have d : N x x = 0 := by
      by_contra h
      exact h (oriented h)
    by_contra hr
    obtain ⟨i,a,b⟩ := parts (x:=x) (y:=x) (by rw [d]; exact Ne.symm hr)
    exact (show ∀ i : Fin 3, i ≠ i+1 by decide) i (step b a)
  have stop {x y : ι} (r : R x y ≠ 0) (z : ι) : R y z = 0 := by
    have h := flat x y y z
    rw [diag, mul_zero] at h
    exact (mul_eq_zero.mp h).resolve_left r
  -- For a residual entry x,y, the triangle neighbors of its endpoints
  -- must have the same colors as for an ordinary forward arc.
  have bridge {x y : ι} (r : R x y ≠ 0) {i j : Fin 3}
      (b : N (t i) x ≠ 0) (a : N y (t (j+1)) ≠ 0) : j = i+1+1 := by
    by_contra h
    have e : N x y ≠ 0 := by
      apply ne_of_eq_of_ne _ r
      by_contra hn
      obtain ⟨k,ak,bk⟩ := parts hn
      exact h ((step bk a).trans (congrArg (· + 1) (step b ak)))
    have skip {l m : Fin 3} (bl : N (t l) x ≠ 0) (am : N y (t (m+1)) ≠ 0) :
        m ≠ l+1 := by
      rintro rfl
      exact nq ⟨t l,x,y,t (l+1+1),bl,e,am,close l⟩
    have ji := (show ∀ i j : Fin 3, j ≠ i+1+1 → j ≠ i+1 → j = i by decide) i j h (skip b a)
    subst j
    -- The reverse entry would have exactly one nonzero pivot term.
    have opp := oriented e
    rw [expansion y x, stop r, add_zero, Finset.sum_eq_single i] at opp
    · exact mul_ne_zero (div_ne_zero a (arc i)) b opp
    · intro k _ hki
      rcases (show ∀ i k : Fin 3, k ≠ i → k = i+1 ∨ i = k+1 by decide) i k hki with hk|hk
      · have ka : N y (t (k+1)) = 0 := by
          by_contra ha
          exact skip b ha hk
        rw [ka, zero_div, zero_mul]
      · have kb : N (t k) x = 0 := by
          by_contra hb
          exact skip hb a hk
        rw [kb, mul_zero]
    · simp
  have outgoing (x) : (∃ i, N x (t (i+1)) ≠ 0) ∨ ∃ y, R x y ≠ 0 := by
    obtain ⟨y,e⟩ := row x
    by_cases h : N x y = R x y
    · exact .inr ⟨y,ne_of_eq_of_ne h.symm e⟩
    obtain ⟨i,a,_⟩ := parts h
    exact .inl ⟨i,a⟩
  have incoming (x) : (∃ i, N (t i) x ≠ 0) ∨ ∃ z, R z x ≠ 0 := by
    obtain ⟨z,e⟩ := col x
    by_cases h : N z x = R z x
    · exact .inr ⟨z,ne_of_eq_of_ne h.symm e⟩
    obtain ⟨i,_,b⟩ := parts h
    exact .inl ⟨i,b⟩
  have ends {x y : ι} (r : R x y ≠ 0) :
      (∃ i, N (t i) x ≠ 0) ∧ ∃ j, N y (t (j+1)) ≠ 0 := by
    refine ⟨(incoming x).resolve_right ?_, (outgoing y).resolve_right ?_⟩
    · rintro ⟨z,h⟩
      exact r (stop h y)
    · rintro ⟨z,h⟩
      exact h (stop r z)
  have assigned (x) : ∃ c : Fin 3, (∀ i, N x (t (i+1)) ≠ 0 → i = c) ∧
      (∀ i, N (t i) x ≠ 0 → i+1 = c) := by
    rcases outgoing x with ⟨j,a⟩|⟨y,r⟩
    · refine ⟨j,?_,fun _ b => (step b a).symm⟩
      intro k ak
      rcases incoming x with ⟨i,b⟩|⟨z,r⟩
      · exact (step b ak).trans (step b a).symm
      · obtain ⟨l,bl⟩ := (ends r).1
        exact (bridge r bl ak).trans (bridge r bl a).symm
    · obtain ⟨⟨i,b⟩,⟨j,a⟩⟩ := ends r
      refine ⟨i+1,fun _ ak => step b ak,?_⟩
      intro l bl
      exact add_right_cancel ((bridge r bl a).symm.trans (bridge r b a))
  choose f hf using assigned
  refine ⟨f,fun i => ((hf (t i)).1 i (arc i)).symm,?_⟩
  intro x y e
  by_cases h : N x y = R x y
  · have r := ne_of_eq_of_ne h.symm e
    obtain ⟨⟨i,b⟩,⟨j,a⟩⟩ := ends r
    rw [← (hf x).2 i b, ← (hf y).1 j a]
    exact bridge r b a
  · obtain ⟨i,a,b⟩ := parts h
    rw [← (hf x).1 i a, ← (hf y).2 i b]

end Sic4.PolePartition

import Mathlib.Data.Set.Basic

/-! Local closure rules for a bipartite component. -/
namespace Sic4.Dyadic

variable {ι : Type}

/-- The two open neighborhoods of an edge are disjoint. Each neighbor of one
endpoint has exactly the neighborhood of the other endpoint. -/
theorem biclique (B U : ι → ι → Prop)
    (sym : ∀ i j, B i j → B j i) (irr : ∀ i, ¬ B i i)
    (bb : ∀ i j k, i ≠ k → B i j → B j k → U k i)
    (ub : ∀ i j k, i ≠ k → U i j → B j k → B i k)
    (dis : ∀ i j, U i j → ¬ B i j) (i j : ι) (h : B i j) :
    (∀ x, ¬ (B i x ∧ B j x)) ∧
    (∀ x y, B i x → (B x y ↔ B j y)) ∧
    (∀ x y, B j x → (B x y ↔ B i y)) := by
  have transfer (a b c t : ι) (ab : B a b) (ac : B a c) (bt : B b t) : B c t := by
    by_cases eq : b = c
    · exact eq ▸ bt
    have cb := bb b a c eq (sym a b ab) ac
    have ct : c ≠ t := by
      intro e
      subst t
      exact dis c b cb (sym b c bt)
    exact ub c b t ct cb bt
  refine ⟨?_, ?_, ?_⟩
  · intro x both
    have ji : j ≠ i := fun e => irr i (e ▸ h)
    exact dis i j (bb j x i ji both.2 (sym i x both.1)) h
  · intro x y ix
    exact ⟨transfer i x j y ix h, transfer i j x y h ix⟩
  · intro x y jx
    exact ⟨transfer j x i y jx (sym i j h), transfer j i x y (sym i j h) jx⟩

end Sic4.Dyadic

import Sic4.PoleThreeBlocks

namespace Sic4.PolePartition

open scoped Classical

variable {ι F : Type} [Field F] [Fintype ι] {N : Matrix ι ι F} {H : Set ι}

/-- In a minimal nonempty subset closed under outgoing edges within H,
every vertex also has an incoming edge. Closure preserves both moments
when the endpoints are restricted to this subset. -/
theorem sink_core (hn : H.Nonempty) (row : ∀ i ∈ H, ∃ j ∈ H, N i j ≠ 0) (m : Moments N H) :
    ∃ S : Set ι, S.Nonempty ∧ S ⊆ H ∧
      (∀ i ∈ S, ∃ j ∈ S, N i j ≠ 0) ∧ (∀ j ∈ S, ∃ i ∈ S, N i j ≠ 0) ∧
      Moments (N.submatrix (Subtype.val : S → ι) (Subtype.val : S → ι)) Set.univ := by
  let family : Set (Set ι) := {S | S.Nonempty ∧ S ⊆ H ∧
    ∀ i ∈ S, ∀ j ∈ H, N i j ≠ 0 → j ∈ S}
  have occupied : family.Nonempty := ⟨H, hn, Set.Subset.rfl, fun _ _ _ hj _ => hj⟩
  obtain ⟨S, ⟨hs, sub, closed⟩, minimal⟩ := (Set.toFinite family).exists_minimal occupied
  have rows (i) (hi : i ∈ S) : ∃ j ∈ S, N i j ≠ 0 := by
    obtain ⟨j, hj, e⟩ := row i (sub hi)
    exact ⟨j, closed i hi j hj e, e⟩
  -- The targets of edges from S form another nonempty closed subset.
  let T := {j ∈ S | ∃ i ∈ S, N i j ≠ 0}
  have targets : T ∈ family := by
    refine ⟨?_, fun _ hj => sub hj.1, ?_⟩
    · obtain ⟨i, hi⟩ := hs
      obtain ⟨j, hj, e⟩ := rows i hi
      exact ⟨j, hj, i, hi, e⟩
    · intro i hi j hj e
      exact ⟨closed i hi.1 j hj e, i, hi.1, e⟩
  have all : S ⊆ T := minimal targets (fun _ hj => hj.1)
  refine ⟨S, hs, sub, rows, fun _ hj => (all hj).2, ?_⟩
  have loc : Localizes N H S S S :=
    ⟨sub, fun i hi _ _ j hj e _ => closed i hi j hj e⟩
  have index (f : ι → F) : (∑ j ∈ S.toFinset, f j) = ∑ j : S, f j :=
    Finset.sum_subtype S.toFinset (fun _ => Set.mem_toFinset) f
  apply moments_of_matrix
  · ext i k
    have first := (loc.transfer m i.property k.property).1
    rw [index] at first
    rw [Matrix.mul_apply, Matrix.zero_apply]
    exact first
  · intro i k r t
    have second := (loc.restrict i.property k.property
      (fun j => N r j * N j t)).trans (m.2 i k r t)
    rw [index] at second
    exact second

end Sic4.PolePartition

import Sic4.TernaryLocal

/-! A directed star at the top degree of the first sparse window. -/
noncomputable section
namespace Sic4.SIC
open Finset

def starLabels : Finset Label := {0, 1, 2, 3, 4, 5, 6}

def starWord : List Letter :=
  List.replicate 560 (1,2) ++ List.replicate 560 (1,3) ++
  List.replicate 560 (1,4) ++ List.replicate 560 (1,5) ++ List.replicate 421 (1,6)

private def spokes : Finset Letter := {(1,2), (1,3), (1,4), (1,5), (1,6)}

theorem star_length : starWord.length = 2661 := by
  simp only [starWord, List.length_append, List.length_replicate]

private theorem seen (e : Letter) : e ∈ starWord ↔ e ∈ spokes := by
  simp only [starWord, List.mem_append, List.mem_replicate, spokes, mem_insert, mem_singleton]
  simp [or_assoc]

theorem star_mem (e : Letter) (h : e ∈ starWord) : e.1 = 1 ∧ e.2 ≠ 0 ∧ e.2 ≠ 1 := by
  rw [seen] at h
  simp only [spokes, mem_insert, mem_singleton] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> decide

private theorem supported : LivesOn starLabels starWord := by
  intro e h
  rw [seen] at h
  simp only [spokes, mem_insert, mem_singleton] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> decide

theorem star_minimal (A : Finset Label) (ha : (0 : Label) ∈ A)
    (h : LivesOn A starWord) : starLabels ⊆ A := by
  have h2 := h (1,2) ((seen _).mpr (by decide))
  have h3 := h (1,3) ((seen _).mpr (by decide))
  have h4 := h (1,4) ((seen _).mpr (by decide))
  have h5 := h (1,5) ((seen _).mpr (by decide))
  have h6 := h (1,6) ((seen _).mpr (by decide))
  intro i hi
  simp only [starLabels, mem_insert, mem_singleton] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ha
  · exact h2.1
  · exact h2.2
  · exact h3.2
  · exact h4.2
  · exact h5.2
  · exact h6.2

private def mult (e : Letter) : ℕ :=
  (if (1,2) == e then 560 else 0) + (if (1,3) == e then 560 else 0) +
  (if (1,4) == e then 560 else 0) + (if (1,5) == e then 560 else 0) +
  (if (1,6) == e then 421 else 0)

private theorem counts (e : Letter) : starWord.count e = mult e := by
  simp only [starWord, List.count_append, List.count_replicate, mult]

private theorem bounds (e : Letter) (h : e ∈ starWord) :
    4 < starWord.count e ∧ starWord.count e ≤ halfBound 0 e := by
  rw [counts]
  rw [seen] at h
  simp only [spokes, mem_insert, mem_singleton] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> decide

private theorem sparse : SparseWord 0 starWord := by
  refine ⟨⟨by rw [star_length]; decide, ?_, ?_⟩, star_length.le, ?_, ?_⟩
  · intro e
    by_cases h : e ∈ starWord
    · exact (bounds e h).2
    · rw [List.count_eq_zero.mpr h]
      exact Nat.zero_le _
  · intro e
    by_cases h : e ∈ starWord
    · right
      exact List.count_eq_zero.mpr fun hs => (star_mem e h).2.2 (star_mem e.swap hs).1
    · exact Or.inl (List.count_eq_zero.mpr h)
  · have eq : univ.filter (fun e => 0 < starWord.count e) = spokes := by
      ext e
      simp only [mem_filter, mem_univ, true_and, List.count_pos_iff, seen]
    rw [eq]
    decide
  · have restrict : (∏ e ∈ spokes, (starWord.count e + 1)) = ∏ e, (starWord.count e + 1) := by
      refine prod_subset (subset_univ _) ?_
      intro e _ h
      rw [List.count_eq_zero.mpr (mt (seen e).mp h), zero_add]
    rw [← restrict]
    simp_rw [counts]
    decide

private theorem no_short (x : Label) (hx : x ∈ starLabels) (nx : x ≠ 0)
    (v : List Letter) (hv : LivesOn (starLabels.erase x) v)
    (u : List Letter) (short : u.length ≤ 4) :
    ¬ starWord.Perm (clearMark 0 (u ++ v)) := by
  have hit : ∃ e ∈ starWord, e.1 = x ∨ e.2 = x := by
    by_contra! h
    have old : LivesOn (starLabels.erase x) starWord := by
      intro e he
      exact ⟨mem_erase.mpr ⟨(h e he).1, (supported e he).1⟩,
        mem_erase.mpr ⟨(h e he).2, (supported e he).2⟩⟩
    exact (notMem_erase x _) (star_minimal _ (mem_erase.mpr ⟨nx.symm, by decide⟩) old hx)
  obtain ⟨e, he, ex⟩ := hit
  have absent : e ∉ v := by
    intro ev
    rcases ex with h | h
    · exact (mem_erase.mp (hv e ev).1).1 h
    · exact (mem_erase.mp (hv e ev).2).1 h
  have keep : decide (e.1 ≠ 0 ∧ e.2 ≠ 0) = true :=
    decide_eq_true ⟨by rw [(star_mem e he).1]; decide, (star_mem e he).2.1⟩
  intro perm
  have n := perm.count_eq e
  rw [clearMark, List.count_filter (p := fun l : Letter => decide (l.1 ≠ 0 ∧ l.2 ≠ 0)) (a := e) keep, List.count_append, List.count_eq_zero.mpr absent,
    add_zero] at n
  exact (not_le_of_gt (bounds e he).1) (n.le.trans (List.count_le_length.trans short))

/-- The star satisfies the divisor budget and every minimal-support restriction. -/
theorem star_target : LocalTarget 0 starLabels starWord := by
  refine ⟨by decide, by decide, by decide, supported, sparse, ?_⟩
  intro x hx nx v hv i _ j _ alt
  exfalso
  rcases alt with perm | ⟨k, _, l, _, perm⟩
  · exact no_short x hx nx v hv [(i,x),(x,j)] (by simp) perm
  · exact no_short x hx nx v hv [(i,x),(x,j),(k,x),(x,l)] (by simp) perm

end Sic4.SIC

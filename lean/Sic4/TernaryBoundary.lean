import Sic4.TernaryLocal

/-! Top-degree functionals on a word and its reversal. -/
noncomputable section
namespace Sic4.SIC
open Finset

def tip (m w : List Letter) : ZMod 3 := by
  classical
  exact if w.Perm m then 1 else 0

def boundary (a : Label) (m w : List Letter) : ZMod 3 :=
  tip m w - tip m (w.map (reverseLetter a))

theorem reverse_twice (a : Label) (w : List Letter) :
    (w.map (reverseLetter a)).map (reverseLetter a) = w := by
  have inv : reverseLetter a ∘ reverseLetter a = id := by
    funext l
    obtain ⟨i,j⟩ := l
    by_cases h : i = a <;> by_cases k : j = a <;> simp [reverseLetter,h,k]
  rw [List.map_map, inv,List.map_id]

theorem boundary_perm (a : Label) (m w v : List Letter) (p : w.Perm v) :
    boundary a m w = boundary a m v := by
  have t (r s : List Letter) (h : r.Perm s) : tip m r = tip m s := by
    have e : r.Perm m ↔ s.Perm m := ⟨fun f => h.symm.trans f,fun f => h.trans f⟩
    simp only [tip, e]
  rw [boundary,boundary,t w v p,t _ _ (p.map _)]

theorem boundary_rev (a : Label) (m w : List Letter) :
    boundary a m (w.map (reverseLetter a)) = -boundary a m w := by
  rw [boundary,reverse_twice,boundary,neg_sub]

theorem boundary_support (a : Label) (m w : List Letter) (nz : boundary a m w ≠ 0) :
    w.Perm m ∨ w.Perm (m.map (reverseLetter a)) := by
  by_cases q : w.Perm m
  · exact .inl q
  by_cases r : (w.map (reverseLetter a)).Perm m
  · exact .inr (by simpa only [reverse_twice] using r.map (reverseLetter a))
  exact (nz (by simp [boundary,tip,q,r])).elim

theorem boundary_degree (a : Label) (m w : List Letter) (nz : boundary a m w ≠ 0) :
    w.length = m.length := by
  rcases boundary_support a m w nz with h|h
  · exact h.length_eq
  · simpa only [List.length_map] using h.length_eq

theorem boundary_shape (a c : Label) (ca : c ≠ a) (m : List Letter)
    (star : ∀ l ∈ m, l.1 = c ∧ l.2 ≠ a ∧ l.2 ≠ c) (w : List Letter)
    (nz : boundary a m w ≠ 0) :
    (∀ l ∈ w, l.1 = c ∧ l.2 ≠ a ∧ l.2 ≠ c) ∨
    (∀ l ∈ w, l.2 = c ∧ l.1 ≠ a ∧ l.1 ≠ c) := by
  rcases boundary_support a m w nz with h|h
  · exact .inl (fun l hl => star l (h.mem_iff.mp hl))
  right
  intro l hl
  obtain ⟨⟨i,j⟩,he,rfl⟩ := List.mem_map.mp (h.mem_iff.mp hl)
  obtain ⟨e,ja,jc⟩ := star (i,j) he
  change i = c at e
  subst i
  simp [reverseLetter,ca,ja,jc]

theorem boundary_one (a c : Label) (ca : c ≠ a) (m : List Letter) (pos : 0 < m.length)
    (star : ∀ l ∈ m, l.1 = c ∧ l.2 ≠ a ∧ l.2 ≠ c) :
    boundary a m m = 1 := by
  have no : ¬ (m.map (reverseLetter a)).Perm m := by
    intro h
    obtain ⟨⟨i,j⟩,hi⟩ := List.exists_mem_of_ne_nil m (List.ne_nil_of_length_pos pos)
    obtain ⟨e,ja,jc⟩ := star (i,j) hi
    have hj := (star _ (h.mem_iff.mp (List.mem_map_of_mem hi))).1
    change i = c at e
    subst i
    exact jc (by simpa [reverseLetter,ca,ja] using hj)
  simp [boundary,tip,no]

end Sic4.SIC

import Sic4.TernaryPaths
import Sic4.TernarySupport

/-! Encoding a word on one additional label by two-edge paths and an
unchanged word on the original labels. -/

namespace Sic4.SIC

def pathBlocks (x : Label) (p : List Letter) : List Letter :=
  p.flatMap (fun e => [(e.1, x), (x, e.2)])

variable {a : Label} {g : List Letter → ZMod 3}

/-- Attach the mark to the unused end of each path. The packing works
with any suffix, since the moment equations are linear in whole words. -/
private theorem pack_suffix (h : OddMoments a g) {A : Finset Label} (root : a ∈ A)
    {x : Label} (fresh : x ∉ A) {w : List Letter} (base : LivesOn (insert x A) w) :
    ∃ p v : List Letter, LivesOn A p ∧ LivesOn A v ∧
      ∀ u, g (w ++ u) ≠ 0 ↔ g (pathBlocks x p ++ (v ++ u)) ≠ 0 := by
  have move (e : Letter) (w u : List Letter) :
      g (e :: (w ++ u)) = g (w ++ (e :: u)) := h.1.1 _ _ List.perm_middle.symm
  induction w with
  | nil => exact ⟨[], [], by simp [LivesOn], by simp [LivesOn], fun _ => Iff.rfl⟩
  | cons l w ih =>
    obtain ⟨i, j⟩ := l
    obtain ⟨⟨hi, hj⟩, hw⟩ := livesOn_cons.mp base
    obtain ⟨p, v, hp, hv, eq⟩ := ih hw
    have step (u) : g (((i, j) :: w) ++ u) ≠ 0 ↔
        g ((i, j) :: (pathBlocks x p ++ (v ++ u))) ≠ 0 := by
      rw [List.cons_append, move (i, j) w u, ← List.append_assoc,
        move (i, j) (pathBlocks x p ++ v) u, List.append_assoc]
      exact eq ((i, j) :: u)
    change i ∈ insert x A at hi
    change j ∈ insert x A at hj
    rcases Finset.mem_insert.mp hi with ei | hia <;>
      rcases Finset.mem_insert.mp hj with ej | hja
    · subst i j
      refine ⟨p, v, hp, hv, fun u => ?_⟩
      rw [step, h.1.2.1]
    · subst i
      refine ⟨(a, j) :: p, v, livesOn_cons.mpr ⟨⟨root, hja⟩, hp⟩, hv, fun u => ?_⟩
      rw [step]
      change _ ↔ g ((a, x) :: (x, j) :: (pathBlocks x p ++ (v ++ u))) ≠ 0
      rw [h.1.2.2.1]
    · subst j
      refine ⟨(i, a) :: p, v, livesOn_cons.mpr ⟨⟨hia, root⟩, hp⟩, hv, fun u => ?_⟩
      let r := pathBlocks x p ++ (v ++ u)
      have xa : x ≠ a := fun e => fresh (e.symm ▸ root)
      have en := h.attach x ((i, x) :: r)
      rw [if_neg xa, ← h.1.1 _ _ (List.Perm.swap (x, a) (i, x) r)] at en
      rw [step]
      change g ((i, x) :: r) ≠ 0 ↔ g ((i, x) :: (x, a) :: r) ≠ 0
      rw [← en, mul_ne_zero_iff]
      exact and_iff_right (by decide)
    · refine ⟨p, (i, j) :: v, hp, livesOn_cons.mpr ⟨⟨hia, hja⟩, hv⟩, fun u => ?_⟩
      rw [step, List.cons_append, move (i, j) (pathBlocks x p)]

theorem OddMoments.pack (h : OddMoments a g) {A : Finset Label} (root : a ∈ A)
    {x : Label} (fresh : x ∉ A) {w : List Letter} (base : LivesOn (insert x A) w)
    (nz : g w ≠ 0) :
    ∃ p v : List Letter, LivesOn A p ∧ LivesOn A v ∧ g (pathBlocks x p ++ v) ≠ 0 := by
  obtain ⟨p, v, hp, hv, eq⟩ := pack_suffix h root fresh base
  refine ⟨p, v, hp, hv, ?_⟩
  simpa only [List.append_nil] using (eq []).mp (by simpa only [List.append_nil] using nz)

end Sic4.SIC

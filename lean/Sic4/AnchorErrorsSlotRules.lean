import Sic4.AnchorErrorsSlots

/-! All seven slots persist after a contraction. An isolated slot has
sixteen choices of label. Multiplication by sixteen therefore clears
the new denominator whenever a contraction frees a slot. -/

namespace Sic4.Anchor.Slots
open Graph

def replace (z i : V) (x : V) : V := if x = z then i else x
def moved (z i : V) (E : Edges) : Edges :=
  E.map (Prod.map (replace z i) (replace z i))

theorem moved_append (z i : V) (E F : Edges) :
    moved z i (E ++ F) = moved z i E ++ moved z i F := List.map_append

theorem Free.fixed {E : Edges} {z : V} (h : Free E z) (i : V) : moved z i E = E := by
  unfold moved
  conv_rhs => rw [← List.map_id E]
  apply List.map_congr_left
  intro p hp
  rcases p with ⟨a,b⟩
  obtain ⟨ha,hb⟩ := h _ hp
  change a ≠ z at ha
  change b ≠ z at hb
  simp [replace,ha,hb]

abbrev W := Fin 6
private def mark (z : V) := finSuccEquiv' (n := 6) z

private theorem mark_z (z : V) : mark z z = none := by simp [mark]

private theorem marked {z i : V} (h : i ≠ z) : ∃ a : W, mark z i = some a := by
  cases e : mark z i with
  | none => exact (h ((mark z).injective (e.trans (mark_z z).symm))).elim
  | some a => exact ⟨a,rfl⟩

private theorem isolated {E : Edges} {z : V} (h : Free E z) :
    ∃ F : Arcs W, E.map (Prod.map (mark z) (mark z)) = retain F := by
  induction E with
  | nil => exact ⟨[],rfl⟩
  | cons p E ih =>
    obtain ⟨ha,hb⟩ := h p (List.mem_cons_self ..)
    obtain ⟨a,ea⟩ := marked ha
    obtain ⟨b,eb⟩ := marked hb
    obtain ⟨F,u⟩ := ih fun q hq => h q (List.mem_cons_of_mem _ hq)
    exact ⟨(a,b)::F,by rw [List.map_cons,u,Prod.map_apply,ea,eb]; rfl⟩

variable (S : SIC)

theorem one_slot {E : Edges} {z a b : V} (h : Free E z) (ha : a ≠ z) (hb : b ≠ z) :
    16 * delta S ((a,z)::(z,b)::E) =
    (if (E.length + 2)%2 = 0 then 20 else 4) * delta S ((a,b)::E) := by
  obtain ⟨F,hF⟩ := isolated h
  obtain ⟨u,hu⟩ := marked ha
  obtain ⟨v,hv⟩ := marked hb
  have len : E.length = F.length := by simpa using congrArg List.length hF
  rw [← delta_relabel S (mark z) ((a,z)::(z,b)::E),
    ← delta_relabel S (mark z) ((a,b)::E)]
  simp only [List.map_cons,Prod.map_apply,hF,mark_z,hu,hv,delta_one_path,len]
  rw [show (some u,some v)::retain F = retain ((u,v)::F) from rfl,delta_isolate]
  ring

theorem two_slots {E : Edges} {z a b c d : V} (h : Free E z) (ha : a ≠ z)
    (hb : b ≠ z) (hc : c ≠ z) (hd : d ≠ z) :
    16 * delta S ((a,z)::(z,b)::(c,z)::(z,d)::E) =
    4 * (delta S ((a,b)::(c,d)::E) + delta S ((a,d)::(c,b)::E)) := by
  obtain ⟨F,hF⟩ := isolated h
  obtain ⟨u,hu⟩ := marked ha
  obtain ⟨v,hv⟩ := marked hb
  obtain ⟨w,hw⟩ := marked hc
  obtain ⟨t,ht⟩ := marked hd
  rw [← delta_relabel S (mark z) ((a,z)::(z,b)::(c,z)::(z,d)::E),
    ← delta_relabel S (mark z) ((a,b)::(c,d)::E),
    ← delta_relabel S (mark z) ((a,d)::(c,b)::E)]
  simp only [List.map_cons,Prod.map_apply,hF,mark_z,hu,hv,hw,ht,delta_two_paths]
  rw [show (some u,some v)::(some w,some t)::retain F =
    retain ((u,v)::(w,t)::F) from rfl,delta_isolate,
    show (some u,some t)::(some w,some v)::retain F =
    retain ((u,t)::(w,v)::F) from rfl,delta_isolate]
  ring

theorem pair_slots (E : Edges) {z i : V} (hi : i ≠ z) :
    16 * delta S ((z,i)::(i,z)::E) =
      16 * delta S E + 4 * delta S (moved z i E) := by
  obtain ⟨a,ha⟩ := marked hi
  let F := E.map (Prod.map (mark z) (mark z))
  have replace_eq (x : V) : mark z (replace z i x) = some (merge a (mark z x)) := by
    by_cases hz : x = z
    · simp [replace,hz,mark_z,ha,merge]
    obtain ⟨b,hb⟩ := marked hz
    simp [replace,hz,hb,merge]
  have e : (moved z i E).map (Prod.map (mark z) (mark z)) = retain (join a F) := by
    simp only [moved,retain,join,F,List.map_map]
    refine List.map_congr_left fun p _ => ?_
    cases p
    simp [replace_eq]
  rw [← delta_relabel S (mark z) ((z,i)::(i,z)::E),← delta_relabel S (mark z) E,
    ← delta_relabel S (mark z) (moved z i E), e,delta_isolate]
  simp only [List.map_cons,Prod.map_apply,mark_z,ha]
  change 16 * delta S (digons a F 1) = 16 * delta S F + 4 * (16 * delta S (join a F))
  rw [delta_digons]
  ring

theorem shortcut {z a b : V} {E : Edges} (h : Balanced ((a,z)::(z,b)::E)) :
    Balanced ((a,b)::E) := by
  change List.Perm (a :: z :: E.map Prod.fst) (z :: b :: E.map Prod.snd) at h
  simpa [Balanced] using (List.Perm.swap _ _ _).trans h

theorem two_shortcuts {z a b c d : V} {E : Edges}
    (h : Balanced ((a,z)::(z,b)::(c,z)::(z,d)::E)) :
    Balanced ((a,b)::(c,d)::E) ∧ Balanced ((a,d)::(c,b)::E) := by
  have t : Balanced ((c,z)::(z,d)::(a,b)::E) :=
    (shortcut h).perm ((List.Perm.swap _ _ _).trans ((List.Perm.swap _ _ _).cons _))
  have p := (shortcut t).perm (List.Perm.swap _ _ _)
  exact ⟨p,p.trans (List.Perm.swap _ _ _)⟩

end Sic4.Anchor.Slots

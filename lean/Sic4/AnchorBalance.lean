import Sic4.AnchorContract

/-! A graph is balanced when the list of sources agrees with the list of
targets up to permutation. This formulation is decidable on finite data. -/
namespace Sic4.Anchor.Graph

variable {V W : Type}

def Balanced (E : Arcs V) : Prop := (E.map Prod.fst).Perm (E.map Prod.snd)

instance [DecidableEq V] (E : Arcs V) : Decidable (Balanced E) := by
  unfold Balanced
  infer_instance

variable {E F : Arcs V}

theorem Balanced.perm (h : Balanced E) (p : E.Perm F) : Balanced F :=
  ((p.map _).symm.trans h).trans (p.map _)

theorem Balanced.map (h : Balanced E) (f : V → W) :
    Balanced (E.map (Prod.map f f)) := by
  unfold Balanced at h ⊢
  simp only [List.map_map]
  simpa only [List.map_map] using h.map f

theorem Balanced.loop (a : V) : Balanced ((a,a)::E) ↔ Balanced E := by
  simp [Balanced]

theorem Balanced.digon (a b : V) : Balanced ((a,b)::(b,a)::E) ↔ Balanced E := by
  change List.Perm (a :: b :: E.map Prod.fst) (b :: a :: E.map Prod.snd) ↔ _
  constructor
  · intro h
    simpa [Balanced] using (List.Perm.swap _ _ _).trans h
  · intro h
    exact (h.cons b |>.cons a).trans (List.Perm.swap _ _ _)

theorem Balanced.of_retain (h : Balanced (retain E)) : Balanced E := by
  classical
  have u : List.Perm ((E.map Prod.fst).map some) ((E.map Prod.snd).map some) := by
    unfold Balanced retain at h
    simpa only [List.map_map] using h
  letI : BEq (Option V) := instBEqOfDecidableEq
  refine List.perm_iff_count.mpr fun x => ?_
  have hi : Function.Injective (some : V → Option V) := fun _ _ e => Option.some.inj e
  simpa only [List.count_map_of_injective _ _ hi] using
    u.count_eq (some x)

theorem Balanced.shortcut {A : Arcs (Option V)} (a b : V)
    (h : Balanced ((some a,none)::(none,some b)::A)) :
    Balanced ((some a,some b)::A) := by
  change List.Perm (some a :: none :: A.map Prod.fst) (none :: some b :: A.map Prod.snd) at h
  simpa [Balanced] using (List.Perm.swap _ _ _).trans h

theorem Balanced.one_path (a b : V)
    (h : Balanced ((some a,none)::(none,some b)::retain E)) :
    Balanced ((a,b)::E) := of_retain (shortcut a b h)

theorem Balanced.two_paths (a b c d : V)
    (h : Balanced ((some a,none)::(none,some b)::(some c,none)::(none,some d)::retain E)) :
    Balanced ((a,b)::(c,d)::E) ∧ Balanced ((a,d)::(c,b)::E) := by
  have e := shortcut a b h
  have w : Balanced ((some c,none)::(none,some d)::(some a,some b)::retain E) :=
    e.perm ((List.Perm.swap _ _ _).trans ((List.Perm.swap _ _ _).cons _))
  have p : Balanced ((a,b)::(c,d)::E) :=
    of_retain ((shortcut c d w).perm (List.Perm.swap _ _ _))
  exact ⟨p, p.trans (List.Perm.swap _ _ _)⟩

end Sic4.Anchor.Graph

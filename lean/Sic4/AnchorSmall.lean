import Sic4.AnchorBalance

/-! Any balanced graph with fewer than nine edges or fewer than three
vertices has a configuration-independent homomorphism sum. Loops are
deleted first. At a vertex of degree at most two we contract the incident
paths. On at most two vertices, any incident path is a digon. -/
noncomputable section
namespace Sic4.Anchor.Graph

open Finset
open scoped Classical

variable {V : Type}

/-- Collect the edges away from the distinguished vertex. -/
private theorem away_none (E : Arcs (Option V))
    (h₁ : none ∉ E.map Prod.fst) (h₂ : none ∉ E.map Prod.snd) :
    ∃ F : Arcs V, E = retain F := by
  induction E with
  | nil => exact ⟨[],rfl⟩
  | cons p E ih =>
    obtain ⟨x,y⟩ := p
    simp only [List.map_cons,List.mem_cons,not_or] at h₁ h₂
    obtain ⟨F,rfl⟩ := ih h₁.2 h₂.2
    cases x with
    | none => exact (h₁.1 rfl).elim
    | some a =>
      cases y with
      | none => exact (h₂.1 rfl).elim
      | some b => exact ⟨(a,b)::F,rfl⟩

private def LoopFree (E : Arcs V) := ∀ i, (i,i) ∉ E

/-- Move a pair of incidences at the distinguished vertex to the front. -/
private theorem peel (E : Arcs (Option V)) (h : LoopFree E)
    (u : none ∈ E.map Prod.fst) (v : none ∈ E.map Prod.snd) :
    ∃ (a b : V) (F : Arcs (Option V)),
      E.Perm ((some a,none)::(none,some b)::F) ∧ LoopFree F := by
  obtain ⟨⟨a,y⟩,ha,rfl⟩ := List.mem_map.mp v
  obtain ⟨⟨x,b⟩,hb,rfl⟩ := List.mem_map.mp u
  cases a with
  | none => exact (h none ha).elim
  | some a =>
    cases b with
    | none => exact (h none hb).elim
    | some b =>
      let F := E.erase (some a,none)
      have p : E.Perm ((some a,none)::F) := List.perm_cons_erase ha
      have q : (none,some b) ∈ F := by
        simpa using p.mem_iff.mp hb
      have r := p.trans ((List.perm_cons_erase q).cons _)
      refine ⟨a,b,_,r,fun i hi => h i (r.mem_iff.mpr ?_)⟩
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hi)

private theorem sum_degree [Fintype V] (L : List V) :
    ∑ i, L.count i = L.length := by
  induction L with
  | nil => simp
  | cons i L ih =>
    simp [List.count_cons,sum_add_distrib,ih]

private theorem find_vertex [Fintype V] [Nonempty V] (E : Arcs V)
    (small : E.length < 9 ∨ Fintype.card V < 3) :
    ∃ i : V, (E.map Prod.fst).count i ≤ 2 ∨ Fintype.card V < 3 := by
  by_contra fail
  push_neg at fail
  have large : 3 ≤ Fintype.card V := (fail (Classical.arbitrary V)).2
  have le : ∑ _i : V, 3 ≤ ∑ i, (E.map Prod.fst).count i :=
    sum_le_sum fun i _ => (fail i).1
  rw [sum_degree,List.length_map,sum_const,card_univ,smul_eq_mul] at le
  omega

private def Below (S : SIC) (m : ℕ) : Prop :=
  ∀ (W : Type) [Fintype W] (F : Arcs W), F.length + Fintype.card W < m →
    Balanced F → (F.length < 9 ∨ Fintype.card W < 3) → delta S F = 0

private def countNone (E : Arcs (Option V)) :=
  letI : BEq (Option V) := instBEqOfDecidableEq
  (E.map Prod.fst).count none

private theorem counts (E : Arcs (Option V)) (a b : V) :
    countNone ((some a,none)::(none,some b)::E) = countNone E + 1 := by
  unfold countNone
  simp

private theorem peel_or_remove (E : Arcs (Option V)) (h : LoopFree E)
    (bal : Balanced E) :
    (∃ F : Arcs V, E = retain F) ∨ ∃ (a b : V) (F : Arcs (Option V)),
      E.Perm ((some a,none)::(none,some b)::F) ∧ LoopFree F := by
  by_cases u : none ∈ E.map Prod.fst
  · exact Or.inr (peel E h u (bal.mem_iff.mp u))
  · exact Or.inl (away_none E u (fun hv => u (bal.mem_iff.mpr hv)))

variable [Fintype V] (S : SIC)

set_option maxHeartbeats 1300000 in
private theorem delta_small_option (E : Arcs (Option V))
    (h : LoopFree E) (bal : Balanced E)
    (small : E.length < 9 ∨ Fintype.card (Option V) < 3)
    (low : countNone E ≤ 2 ∨ Fintype.card (Option V) < 3)
    (ih : Below S (E.length + Fintype.card (Option V))) :
    delta S E = 0 := by
  rw [Fintype.card_option] at small low ih
  rcases peel_or_remove E h bal with ⟨F,rfl⟩ | ⟨a,b,F,p,hF⟩
  · simp only [length_retain] at small ih
    rw [delta_isolate,ih V F (by omega) bal.of_retain (by omega),mul_zero]
  have len := p.length_eq
  simp only [List.length_cons] at len
  have bal' := bal.perm p
  rw [delta_perm S p]
  by_cases few : Fintype.card V ≤ 1
  · have eq := Fintype.card_le_one_iff.mp few a b
    subst b
    have bf := (Balanced.digon _ _).mp bal'
    have bj : Balanced (join a F) := bf.map (merge a)
    have z := ih (Option V) F (by rw [Fintype.card_option]; omega) bf (by rw [Fintype.card_option]; omega)
    have y := ih V (join a F) (by rw [length_join]; omega) bj (by omega)
    have flip := List.Perm.swap (some a,none) (none,some a) F
    rw [← delta_perm S flip]
    change delta S (digons a F 1) = 0
    rw [delta_digons,z,y,mul_zero,add_zero]
  letI : BEq (Option V) := instBEqOfDecidableEq
  have n : countNone E = countNone F + 1 := by
    rw [← counts F a b]
    exact (p.map Prod.fst).count_eq _
  have fbal := Balanced.shortcut a b bal'
  by_cases zero : countNone F = 0
  · have eq : none ∉ F.map Prod.fst ∧ none ∉ F.map Prod.snd := by
      have u : none ∉ F.map Prod.fst := List.count_eq_zero.mp zero
      have v : none ∉ ((some a,some b)::F).map Prod.snd := by
        rw [← fbal.mem_iff]
        simp [u]
      exact ⟨u,by simpa using v⟩
    obtain ⟨G,rfl⟩ := away_none F eq.1 eq.2
    rw [length_retain] at len
    have z := ih V ((a,b)::G) (by rw [List.length_cons]; omega)
      (Balanced.one_path a b bal') (by rw [List.length_cons]; omega)
    rw [delta_one_path,z,mul_zero]
  have u : none ∈ F.map Prod.fst := List.count_pos_iff.mp (Nat.pos_of_ne_zero zero)
  have v : none ∈ F.map Prod.snd := by
    have t : none ∈ ((some a,some b)::F).map Prod.fst := by simp [u]
    simpa using fbal.mem_iff.mp t
  obtain ⟨c,d,G,r,_⟩ := peel F hF u v
  have m : countNone F = countNone G + 1 := by
    rw [← counts G c d]
    exact (r.map Prod.fst).count_eq _
  have ug : none ∉ G.map Prod.fst := List.count_eq_zero.mp (show countNone G = 0 by omega)
  have e := (r.cons (none,some b)).cons (some a,none)
  have all := bal'.perm e
  have vg : none ∉ G.map Prod.snd := by
    have v := all.count_eq none
    simp at v
    exact List.count_eq_zero.mp (by rw [← v]; exact List.count_eq_zero.mpr ug)
  obtain ⟨H,rfl⟩ := away_none G ug vg
  have hlen := r.length_eq
  simp only [List.length_cons,length_retain] at hlen
  obtain ⟨g₁,g₂⟩ := Balanced.two_paths a b c d all
  have z₁ := ih V _ (by simp only [List.length_cons]; omega) g₁
    (by simp only [List.length_cons]; omega)
  have z₂ := ih V _ (by simp only [List.length_cons]; omega) g₂
    (by simp only [List.length_cons]; omega)
  rw [delta_perm S e,delta_two_paths,z₁,z₂,add_zero,mul_zero]

set_option maxHeartbeats 1300000 in
private theorem delta_small_step (E : Arcs V) (bal : Balanced E)
    (small : E.length < 9 ∨ Fintype.card V < 3)
    (ih : Below S (E.length + Fintype.card V)) :
    delta S E = 0 := by
  by_cases loop : ∃ i, (i,i) ∈ E
  · obtain ⟨i,hi⟩ := loop
    have p := List.perm_cons_erase hi
    have len := p.length_eq
    rw [List.length_cons] at len
    have eq := ih V _ (by omega) ((Balanced.loop i).mp (bal.perm p)) (by omega)
    rw [delta_perm S p,delta_loop,eq,mul_zero]
  have free : LoopFree E := fun i hi => loop ⟨i,hi⟩
  cases isEmpty_or_nonempty V with
  | inl empty =>
    have e : E = [] := by
      cases E with
      | nil => rfl
      | cons a _ => exact isEmptyElim a.1
    simp [e,delta,hom]
  | inr ne =>
    obtain ⟨i,low⟩ := find_vertex E small
    let W := { j : V // j ≠ i }
    let f : V ≃ Option W := (Equiv.optionSubtypeNe i).symm
    let F := E.map (Prod.map f f)
    have len : F.length = E.length := List.length_map _
    have card : Fintype.card V = Fintype.card (Option W) := Fintype.card_congr f
    have ok : LoopFree F := by
      intro v hv
      obtain ⟨⟨a,b⟩,hab,e⟩ := List.mem_map.mp hv
      have u : f a = f b := (congrArg Prod.fst e).trans (congrArg Prod.snd e).symm
      exact free b ((f.injective u) ▸ hab)
    have count : countNone F = (E.map Prod.fst).count i := by
      letI : DecidableEq W := fun a b => Classical.propDecidable (a = b)
      letI : BEq (Option W) := instBEqOfDecidableEq
      have e : f i = none := Equiv.optionSubtypeNe_symm_self i
      have m : F.map Prod.fst = (E.map Prod.fst).map f := by
        simp only [F,List.map_map]
        rfl
      unfold countNone
      rw [m,← e]
      exact List.count_map_of_injective _ _ f.injective _
    rw [← delta_relabel S f E]
    apply delta_small_option S F ok (bal.map f) (by omega) (by omega)
    rw [len,← card]
    exact ih

private theorem delta_below (m : ℕ) : Below S m := by
  induction m with
  | zero =>
    intro W _ E len
    omega
  | succ m ih =>
    intro W _ E len bal small
    apply delta_small_step S E bal small
    intro W' _ F len'
    exact ih W' F (by omega)

/-- The graph reduction has no nonconstant term with fewer than three
vertices or fewer than nine edges. This includes graphs with loops. -/
theorem delta_small (E : Arcs V) (bal : Balanced E)
    (small : E.length < 9 ∨ Fintype.card V < 3) : delta S E = 0 :=
  delta_below S (E.length + Fintype.card V + 1) V E (Nat.lt_succ_self _) bal small

end Sic4.Anchor.Graph

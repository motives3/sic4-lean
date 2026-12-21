import Sic4.AnchorErrorsSlotRules

/-!
# Local integer updates of seven-slot graphs

The semantic invariant takes the actual graph only in the proof. A
transition reads the packed adjacency and a short list of incidences.
No graph permutation search or recursive dependent type is involved.
-/

namespace Sic4.Anchor.Slots
open Graph Elim

structure Key where
  word : ℕ
  size : ℕ
  holes : ℕ
  deriving DecidableEq

structure Record where
  key : Key
  row : Sparse ℕ

/-- Each slot already freed accounts for a factor sixteen. -/
def Computes (x : ℕ → ℝ) (S : SIC) (q : Key) (r : Sparse ℕ) : Prop :=
  ∀ E : Edges, code E = q.word → E.length = q.size → E.length ≤ 24 → Balanced E →
    delta S E = 16^q.holes * value x r

def Good (x : ℕ → ℝ) (S : SIC) (d : Record) := Computes x S d.key d.row

def replaceFront (q : Key) (P Q : Edges) (freed : ℕ) : Key :=
  ⟨code Q + (q.word - code P),Q.length + (q.size-P.length),q.holes+freed⟩

variable {x : ℕ → ℝ} {S : SIC} {q : Key} {u v : Record}

theorem Good.replace (h : Good x S u) {E F P Q : Edges} {f : ℕ}
    (matchKey : u.key = replaceFront q P Q f)
    (hc : code E = q.word) (hs : E.length = q.size) (le : E.length ≤ 24)
    (eq : E.Perm (P ++ F)) (bal : Balanced (Q ++ F)) (len : Q.length ≤ P.length) :
    delta S (Q ++ F) = 16^(q.holes+f) * value x u.row := by
  have hh := eq.length_eq
  rw [List.length_append] at hh
  have hp := code_perm eq
  rw [code_append] at hp
  unfold Good at h
  rw [matchKey] at h
  refine h (Q ++ F) ?_ ?_ ?_ bal
  · rw [code_append,replaceFront,← hc,hp,Nat.add_sub_cancel_left]
  · rw [List.length_append,replaceFront,← hs,hh,Nat.add_sub_cancel_left]
  · rw [List.length_append]
    omega

theorem small (h : q.size < 9) : Computes x S q [] := by
  intro E _ len _ bal
  rw [delta_small S E bal (.inl (len.trans_lt h))]
  simp [value]

def loopFactor (q : Key) : ℤ := 5^(q.size/2 - (q.size-1)/2)

theorem loop (a : V) (h : Good x S u) (ok : has q.word [(a,a)] = true)
    (k : u.key = replaceFront q [(a,a)] [] 0) :
    Computes x S q (scale (loopFactor q) u.row) := by
  intro E hc hs le bal
  obtain ⟨F,e,_⟩ := extract le (hc.symm ▸ ok : has (code E) [(a,a)] = true)
  have f : E.Perm ((a,a)::F) := e
  have okF : Balanced F := (Balanced.loop a).mp (bal.perm f)
  have t := h.replace k hc hs le e okF (by simp)
  have sz : q.size = F.length+1 := hs.symm.trans f.length_eq
  rw [delta_perm S f,delta_loop,value_scale,loopFactor,sz,Nat.add_sub_cancel]
  change delta S F = 16^q.holes * value x u.row at t
  rw [t]
  push_cast
  ring

def oneFactor (q : Key) : ℤ := if q.size % 2 = 0 then 20 else 4

def detached (q : Key) (P : Edges) (z : V) : Bool :=
  has q.word P && clear (q.word - code P) z

theorem detach {E P : Edges} {z : V}
    (ok : detached q P z = true) (hc : code E = q.word) (le : E.length ≤ 24) :
    ∃ F, E.Perm (P ++ F) ∧ Free F z := by
  rw [detached,← hc] at ok
  obtain ⟨p,h⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨F,e,k⟩ := extract le p
  have hl := e.length_eq
  rw [List.length_append] at hl
  exact ⟨F,e,free_of_clear (by omega) (by rw [k]; exact h)⟩

theorem one (z a b : V) (ha : a ≠ z) (hb : b ≠ z) (h : Good x S u)
    (ok : detached q [(a,z),(z,b)] z = true)
    (k : u.key = replaceFront q [(a,z),(z,b)] [(a,b)] 1) :
    Computes x S q (scale (oneFactor q) u.row) := by
  intro E hc hs le bal
  obtain ⟨F,e,hf⟩ := detach ok hc le
  have f : E.Perm ((a,z)::(z,b)::F) := e
  have t := h.replace k hc hs le e (shortcut (bal.perm f)) (by simp)
  have sz : q.size = F.length+2 := hs.symm.trans f.length_eq
  change delta S ((a,b)::F) = _ at t
  apply mul_left_cancel₀ (by norm_num : (16 : ℝ) ≠ 0)
  rw [delta_perm S f,one_slot S hf ha hb,t,value_scale,oneFactor,sz,pow_succ]
  split <;> push_cast <;> ring

def forkRow (r s : Sparse ℕ) := scale 4 (r ++ s)

theorem two (z a b c d : V) (ha : a ≠ z) (hb : b ≠ z) (hc : c ≠ z) (hd : d ≠ z)
    (h : Good x S u) (g : Good x S v)
    (ok : detached q [(a,z),(z,b),(c,z),(z,d)] z = true)
    (k : u.key = replaceFront q [(a,z),(z,b),(c,z),(z,d)] [(a,b),(c,d)] 1)
    (l : v.key = replaceFront q [(a,z),(z,b),(c,z),(z,d)] [(a,d),(c,b)] 1) :
    Computes x S q (forkRow u.row v.row) := by
  intro E hE hs le bal
  obtain ⟨F,e,hf⟩ := detach ok hE le
  have f : E.Perm ((a,z)::(z,b)::(c,z)::(z,d)::F) := e
  obtain ⟨p,r⟩ := two_shortcuts (bal.perm f)
  have t := h.replace k hE hs le e p (by simp)
  have w := g.replace l hE hs le e r (by simp)
  change delta S ((a,b)::(c,d)::F) = _ at t
  change delta S ((a,d)::(c,b)::F) = _ at w
  apply mul_left_cancel₀ (by norm_num : (16 : ℝ) ≠ 0)
  rw [delta_perm S f,two_slots S hf ha hb hc hd,t,w,forkRow,value_scale,value_append,pow_succ]
  push_cast
  ring

def pairedRow (r s : Sparse ℕ) := r ++ scale 4 s

/-- After removing one digon, list the remaining arcs incident on z.
The packed degree test checks that no incident arc was omitted. -/
theorem pair (z i : V) (contacts : Edges) (hi : i ≠ z) (h : Good x S u) (g : Good x S v)
    (ok : detached q ((z,i)::(i,z)::contacts) z = true)
    (k : u.key = replaceFront q ((z,i)::(i,z)::contacts) contacts 0)
    (l : v.key = replaceFront q ((z,i)::(i,z)::contacts) (moved z i contacts) 1) :
    Computes x S q (pairedRow u.row v.row) := by
  intro E hc hs le bal
  obtain ⟨F,e,hf⟩ := detach ok hc le
  have f : E.Perm ((z,i)::(i,z)::(contacts ++ F)) := e
  have p := (Balanced.digon _ _).mp (bal.perm f)
  have r : Balanced (moved z i contacts ++ F) := by
    have d : Balanced (moved z i (contacts ++ F)) := p.map (replace z i)
    rwa [moved_append,hf.fixed] at d
  have t := h.replace k hc hs le e p (by simp; omega)
  have w := g.replace l hc hs le e r (by simp [moved]; omega)
  apply mul_left_cancel₀ (by norm_num : (16 : ℝ) ≠ 0)
  rw [delta_perm S f,pair_slots S _ hi,moved_append,hf.fixed,t,w,pairedRow,
    value_append,value_scale,pow_succ,Nat.add_zero]
  push_cast
  ring

theorem collect {r s : Sparse ℕ} (h : Computes x S q r) (test : same r s = true) :
    Computes x S q s := by
  intro E hc hs le bal
  rw [← same_value x test]
  exact h E hc hs le bal

end Sic4.Anchor.Slots

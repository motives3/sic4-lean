import Sic4.AnchorErrorsCached

/-!
# Seven-slot graph reflection

Each graph uses seven permanent vertex slots. The packed natural records
seven counts of incidences followed by 49 counts of directed arcs. One
arc contributes three marks, two of which coincide for a loop. The
budget of 24 arcs gives at most 72 marks, so base 128 is sufficient.
-/

namespace Sic4.Anchor.Slots
open Graph

abbrev V := Fin 7
abbrev Pair := V × V
abbrev Edges := Arcs V

def slot (e : Pair) : ℕ := 7 + 7 * e.1.val + e.2.val
def marks (E : Edges) : List ℕ := E.flatMap fun p => [p.1.val,p.2.val,slot p]
def arc (e : Pair) : ℕ :=
  (1 <<< (7 * e.1.val)) + (1 <<< (7 * e.2.val)) + (1 <<< (7 * slot e))

def code (E : Edges) : ℕ := (E.map arc).sum
def digit (x k : ℕ) : ℕ := (x >>> (7 * k)) % 128

@[simp] theorem code_nil : code [] = 0 := rfl
@[simp] theorem code_cons (p : Pair) (E : Edges) : code (p::E) = arc p + code E := by
  simp [code]

@[simp] theorem code_append (E F : Edges) : code (E ++ F) = code E + code F := by
  simp [code]

theorem code_perm {E F : Edges} (h : E.Perm F) : code E = code F := (h.map _).sum_eq

private def rest (L : List ℕ) (k : ℕ) : ℕ :=
  (L.map fun j => if k ≤ j then 128^(j-k) else 0).sum

private theorem code_eq (E : Edges) : code E = rest (marks E) 0 := by
  induction E with
  | nil => rfl
  | cons p E ih =>
    rw [code_cons,ih]
    simp only [marks,rest,arc,List.flatMap_cons,List.cons_append,List.nil_append,
      List.map_cons,List.sum_cons,Nat.zero_le,if_true,Nat.sub_zero,Nat.shiftLeft_eq,
      one_mul,pow_mul,add_assoc]
    rfl

private theorem rest_succ (L : List ℕ) (k : ℕ) :
    rest L k = L.count k + 128 * rest L (k+1) := by
  induction L with
  | nil => simp [rest]
  | cons j L ih =>
    change (if k ≤ j then 128^(j-k) else 0) + rest L k =
      (j::L).count k + 128 * ((if k+1 ≤ j then 128^(j-(k+1)) else 0) + rest L (k+1))
    rw [ih,List.count_cons]
    rcases lt_trichotomy j k with h|h|h
    · simp [if_neg h.not_ge,h.ne,show ¬k+1 ≤ j by omega]
    · subst j
      simp
      omega
    · simp [h.le,h.ne.symm,show k+1 ≤ j from h,
        show j-k = j-(k+1)+1 by omega,pow_succ]
      omega

theorem marks_length (E : Edges) : (marks E).length = 3 * E.length := by
  induction E with
  | nil => rfl
  | cons p E ih =>
    change (p.1.val :: p.2.val :: slot p :: marks E).length = _
    simp only [List.length_cons,ih]
    omega

private theorem digit_rest (L : List ℕ) (h : L.length < 128) (k : ℕ) :
    digit (rest L 0) k = L.count k := by
  have bound (j : ℕ) : L.count j < 128 := List.count_le_length.trans_lt h
  have quotient (i : ℕ) : rest L 0 / 128^i = rest L i := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ,← Nat.div_div_eq_div_mul,ih,rest_succ L i,
        Nat.add_mul_div_left _ _ (by decide : 0 < 128),Nat.div_eq_of_lt (bound i),zero_add]
  rw [digit,Nat.shiftRight_eq_div_pow,pow_mul,show 2^7 = (128 : ℕ) by decide,quotient,
    rest_succ,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (bound k)]

theorem digit_code (E : Edges) (h : E.length ≤ 24) (k : ℕ) :
    digit (code E) k = (marks E).count k := by
  rw [code_eq]
  exact digit_rest _ (by rw [marks_length]; omega) _

private theorem slot_injective (p q : Pair) : slot p = slot q ↔ p = q := by
  constructor
  · intro h
    unfold slot at h
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  · exact congrArg slot

theorem arc_count (E : Edges) (e : Pair) : (marks E).count (slot e) = E.count e := by
  induction E with
  | nil => rfl
  | cons p E ih =>
    change (p.1.val :: p.2.val :: slot p :: marks E).count (slot e) = _
    have a : p.1.val ≠ slot e := by unfold slot; omega
    have b : p.2.val ≠ slot e := by unfold slot; omega
    simp [List.count_cons,a,b,slot_injective,ih]

theorem count_eq (E : Edges) (h : E.length ≤ 24) (e : Pair) :
    digit (code E) (slot e) = E.count e := by rw [digit_code E h,arc_count]

theorem perm_of_code {E F : Edges} (he : E.length ≤ 24) (hf : F.length ≤ 24)
    (h : code E = code F) : E.Perm F := by
  refine List.perm_iff_count.mpr fun e => ?_
  rw [← count_eq E he,← count_eq F hf,h]

def clear (x : ℕ) (z : V) : Bool := digit x z.val == 0

def Free (E : Edges) (z : V) : Prop := ∀ p ∈ E, p.1 ≠ z ∧ p.2 ≠ z

theorem free_of_clear {E : Edges} {z : V} (he : E.length ≤ 24)
    (h : clear (code E) z = true) : Free E z := by
  have d := eq_of_beq h
  rw [digit_code _ he,List.count_eq_zero] at d
  intro p hp
  have f : z.val ∉ [p.1.val,p.2.val,slot p] :=
    fun m => d (List.mem_flatMap.mpr ⟨p,hp,m⟩)
  exact ⟨fun e => f (by simp [e]),fun e => f (by simp [e])⟩

/-- Sufficient digits for a prescribed prefix, checked in sequence.
Repeated occurrences therefore need their full multiplicity. -/
def has : ℕ → Edges → Bool
  | _, [] => true
  | x, p::P => (digit x (slot p) != 0) && has (x - arc p) P

theorem extract {E P : Edges} (he : E.length ≤ 24) (h : has (code E) P = true) :
    ∃ F : Edges, E.Perm (P ++ F) ∧ code F = code E - code P := by
  induction P generalizing E with
  | nil => exact ⟨E,List.Perm.refl _,by simp⟩
  | cons p P ih =>
    rw [has,count_eq E he] at h
    obtain ⟨hp,hq⟩ := Bool.and_eq_true_iff.mp h
    have mem : p ∈ E := by simpa [List.count_eq_zero] using hp
    have a := List.perm_cons_erase mem
    have ae := a.length_eq
    rw [List.length_cons] at ae
    have eq := code_perm a
    rw [code_cons] at eq
    rw [eq,Nat.add_sub_cancel_left] at hq
    obtain ⟨F,u,v⟩ := ih (E := E.erase p) (by omega) hq
    exact ⟨F,a.trans (u.cons p),by rw [eq,code_cons,v]; omega⟩

end Sic4.Anchor.Slots

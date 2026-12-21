import Sic4.AnchorErrorsRadix
import Sic4.AnchorErrorsTree

/-!
# Using positional checks in the graph and substitution certificates

These tests avoid expanding intermediate sparse lists whenever packed
rows have already been checked. The cache for an initial or derived row
may be reused by every query.
-/

namespace Sic4.Anchor.Elim.Radix
open Round

variable {κ δ : Type*}

def accumulate (bits : ℕ) (u : Box) (p : ℕ × ℤ) : Box :=
  if p.2 = 0 then u else ⟨u.number + (p.2 <<< (bits * p.1)), u.weight + |p.2|⟩

private theorem accumulate_eq (bits : ℕ) (r : Sparse ℕ) (p : ℕ × ℤ) :
    accumulate bits (pack bits r) p = pack bits (r ++ [p]) := by
  rw [pack_append]
  rcases p with ⟨i,c⟩
  by_cases z : c = 0
  · simp [accumulate,z,add,pack,code,mass,Int.shiftLeft_eq]
  · simp [accumulate,z,add,pack,code,mass]

theorem accumulate_list (bits : ℕ) (seed r : Sparse ℕ) :
    r.foldl (accumulate bits) (pack bits seed) = pack bits (seed ++ r) := by
  induction r generalizing seed with
  | nil => simp
  | cons p r ih =>
    rw [List.foldl_cons,accumulate_eq,ih,List.append_assoc,List.singleton_append]

def quick (bits : ℕ) (r : Sparse ℕ) : Box := r.foldl (accumulate bits) ⟨0,0⟩

theorem quick_eq (bits : ℕ) (r : Sparse ℕ) : quick bits r = pack bits r :=
  accumulate_list bits [] r

def columns (bits : ℕ) (indices : List (κ × ℕ)) (r : Row κ) : Box :=
  indices.foldl (fun u p => accumulate bits u (p.2,r.coeff p.1)) ⟨0,0⟩

theorem columns_eq (bits : ℕ) (indices : List (κ × ℕ)) (r : Row κ) :
    columns bits indices r = pack bits (expand indices r) := by
  rw [← quick_eq,quick,expand,List.foldl_map]
  rfl

def checkQuery (bits : ℕ) (bank : δ → Box) (indices : List (κ × ℕ))
    (raw : Sparse ℕ) (r : Row κ) (e : Recipe δ) : Bool :=
  entry bits bank (quick bits raw) (columns bits indices r) r e

theorem checkQuery_sound (bits : ℕ) {bank : δ → Sparse ℕ} {cache : δ → Box}
    (hs : ∀ i, cache i = pack bits (bank i)) (indices : List (κ × ℕ))
    (raw : Sparse ℕ) (r : Row κ) (e : Recipe δ)
    (ok : checkQuery bits cache indices raw r e = true) :
    checkEntry bank indices raw r e = true :=
  entry_sound bits hs (quick_eq _ _) (columns_eq _ _ _) ok

def matchesRow (bits : ℕ) (a b : Box) : Bool :=
  zeroTest bits (add a (times (-1) b))

theorem matchesRow_sound (bits : ℕ) {r s : Sparse ℕ} {a b : Box}
    (ha : a = pack bits r) (hb : b = pack bits s) (test : matchesRow bits a b = true) :
    same r s = true := by
  rw [matchesRow,ha,hb,← pack_scale,← pack_append] at test
  exact zeroTest_sound _ _ test

/-- Check the compacted inclusion-exclusion row from the five cached
inputs in the order used by the partition formula. -/
def five (a b c d e : Box) : Box :=
  add (add (add (add a (times (-1) b)) (times (-1) c)) (times (-1) d)) (times 2 e)

theorem five_sound (bits : ℕ) {r s u v w y : Sparse ℕ} {a b c d e f : Box}
    (ha : a = pack bits r) (hb : b = pack bits s) (hc : c = pack bits u)
    (hd : d = pack bits v) (he : e = pack bits w) (hf : f = pack bits y)
    (test : matchesRow bits (five a b c d e) f = true) :
    same (combineFive r s u v w) y = true := by
  refine matchesRow_sound bits ?_ hf test
  simp only [five,ha,hb,hc,hd,he,combineFive,pack_append,pack_scale]

def combine (xs : List Box) : Box := xs.foldr add ⟨0,0⟩

theorem combine_eq (bits : ℕ) (rs : List (Sparse ℕ)) :
    combine (rs.map (pack bits)) = pack bits rs.flatten := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    change add (pack bits r) (combine (rs.map (pack bits))) = _
    rw [ih,List.flatten_cons,pack_append]

def weighted (signs : Fin 120 → ℤ) (terms : Fin 120 → Box) : Box :=
  combine (List.ofFn fun i => times (signs i) (terms i))

theorem weighted_eq (bits : ℕ) (order : Fin 120 ≃ Perm5)
    (terms : Fin 120 → Sparse ℕ) (signs : Fin 120 → ℤ) (cache : Fin 120 → Box)
    (hs : ∀ i, signs i = (Equiv.Perm.sign (order i) : ℤ))
    (hc : ∀ i, cache i = pack bits (terms i)) :
    weighted signs cache = pack bits (signed order terms) := by
  rw [signed,← combine_eq,List.map_ofFn]
  simp only [weighted,hs,hc,Function.comp_def,pack_scale]

theorem minor_sound (bits : ℕ) (order : Fin 120 ≃ Perm5)
    (terms : Fin 120 → Sparse ℕ) (signs : Fin 120 → ℤ) (cache : Fin 120 → Box)
    (hs : ∀ i, signs i = (Equiv.Perm.sign (order i) : ℤ))
    (hc : ∀ i, cache i = pack bits (terms i))
    {goal : Sparse ℕ} {a : Box} (h : a = pack bits goal)
    (test : matchesRow bits (weighted signs cache) a = true) :
    same (signed order terms) goal = true :=
  matchesRow_sound bits (weighted_eq bits order terms signs cache hs hc) h test

end Sic4.Anchor.Elim.Radix

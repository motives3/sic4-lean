import Sic4.AnchorErrorsEliminate

/-!
# Signed positional checks for sparse row identities

A single unbounded integer represents a sparse row. Evaluating a linear
combination of these integers can be much smaller than expanding the
combination and comparing each term with every other term. A separately
computed mass bound prevents cancellations between different digits.
-/

namespace Sic4.Anchor.Elim.Radix

/-- The mass counts terms before any cancellation. -/
def mass (r : Sparse ℕ) : ℤ := (r.map (fun p => |p.2|)).sum

def code (bits : ℕ) (r : Sparse ℕ) : ℤ :=
  (r.map (fun p : ℕ × ℤ => p.2 <<< (bits * p.1))).sum

private def tailCode (B : ℤ) (r : Sparse ℕ) (k : ℕ) : ℤ :=
  (r.map (fun p => if k ≤ p.1 then p.2 * B^(p.1-k) else 0)).sum

theorem coeff_le_mass (r : Sparse ℕ) (k : ℕ) : |coefficient r k| ≤ mass r := by
  induction r with
  | nil => simp [coefficient,mass]
  | cons p r ih =>
    change |(if p.1 = k then p.2 else 0) + coefficient r k| ≤ |p.2| + mass r
    refine (abs_add_le _ _).trans (add_le_add ?_ ih)
    split <;> simp

private theorem code_eq (bits : ℕ) (r : Sparse ℕ) :
    code bits r = tailCode (2^bits) r 0 := by
  simp only [code,tailCode,Nat.zero_le,if_true,Nat.sub_zero,Int.shiftLeft_eq,pow_mul]

private theorem split_code (B : ℤ) (r : Sparse ℕ) (k : ℕ) :
    tailCode B r k = coefficient r k + B * tailCode B r (k+1) := by
  induction r with
  | nil => simp [coefficient,tailCode]
  | cons p r ih =>
    change (if k ≤ p.1 then p.2 * B^(p.1-k) else 0) + tailCode B r k =
      ((if p.1 = k then p.2 else 0) + coefficient r k) +
      B * ((if k+1 ≤ p.1 then p.2 * B^(p.1-(k+1)) else 0) + tailCode B r (k+1))
    rw [ih]
    rcases lt_trichotomy p.1 k with h|h|h
    · rw [if_neg (by omega),if_neg h.ne,if_neg (by omega)]
      ring
    · rw [if_pos h.ge,if_pos h,if_neg (by omega),h,Nat.sub_self,pow_zero]
      ring
    · rw [if_pos h.le, if_neg h.ne', if_pos (show k+1 ≤ p.1 from h),
        show p.1-k = p.1-(k+1)+1 by omega, pow_succ]
      ring

private theorem separated (B c z : ℤ) (bound : |c| < B)
    (eq : c + B*z = 0) : c = 0 ∧ z = 0 := by
  have pos := (abs_nonneg c).trans_lt bound
  have hc : c = 0 := by
    refine Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (d := B) ?_ ?_
    · exact ⟨-z, by rw [mul_neg]; exact eq_neg_of_add_eq_zero_left eq⟩
    · have h : (c.natAbs : ℤ) < (B.natAbs : ℤ) := by
        rw [Int.natCast_natAbs,Int.natCast_natAbs,abs_of_pos pos]
        exact bound
      exact_mod_cast h
  rw [hc,zero_add] at eq
  exact ⟨hc,(mul_eq_zero.mp eq).resolve_left pos.ne'⟩

theorem code_zero {bits : ℕ} {r : Sparse ℕ}
    (bound : mass r < 2^bits) (eq : code bits r = 0) :
    cancels r = true := by
  have chain (k : ℕ) : tailCode (2^bits) r k = 0 := by
    induction k with
    | zero => exact (code_eq bits r).symm.trans eq
    | succ k ih =>
      rw [split_code] at ih
      exact (separated _ _ _ ((coeff_le_mass r k).trans_lt bound) ih).2
  apply List.all_eq_true.mpr
  intro p _
  have e := chain p.1
  rw [split_code] at e
  exact beq_iff_eq.mpr (separated _ _ _ ((coeff_le_mass r p.1).trans_lt bound) e).1

structure Box where
  number : ℤ
  weight : ℤ
  deriving DecidableEq

def pack (bits : ℕ) (r : Sparse ℕ) : Box := ⟨code bits r, mass r⟩

def add (u v : Box) : Box := ⟨u.number + v.number, u.weight + v.weight⟩

def times (a : ℤ) (v : Box) : Box := ⟨a * v.number, |a| * v.weight⟩

def zeroTest (bits : ℕ) (u : Box) : Bool :=
  (u.number == 0) && (u.weight < (2:ℤ)^bits)

theorem zeroTest_sound (bits : ℕ) (r : Sparse ℕ) (test : zeroTest bits (pack bits r) = true) :
    cancels r = true := by
  obtain ⟨u,v⟩ := Bool.and_eq_true_iff.mp test
  exact code_zero (bits := bits) (of_decide_eq_true v) (eq_of_beq u)

theorem pack_append (bits : ℕ) (r s : Sparse ℕ) :
    pack bits (r ++ s) = add (pack bits r) (pack bits s) := by
  simp [pack,add,code,mass]

theorem pack_scale (bits : ℕ) (a : ℤ) (r : Sparse ℕ) :
    pack bits (scale a r) = times a (pack bits r) := by
  induction r with
  | nil => simp [pack,scale,code,mass,times]
  | cons p r ih =>
    rw [scale,List.map_cons]
    change pack bits ([(p.1,a*p.2)] ++ scale a r) = times a (pack bits ([p] ++ r))
    rw [pack_append,pack_append,ih]
    simp [pack,times,add,code,mass,Int.shiftLeft_eq,abs_mul,mul_add,mul_assoc]

variable {δ κ : Type*} {n : ℕ}

def mix (bank : δ → Box) (seed : Box) (uses : Sparse δ) : Box :=
  uses.foldl (fun u p => add u (times p.2 (bank p.1))) seed

theorem mix_eq (bits : ℕ) {bank : δ → Sparse ℕ} {cached : δ → Box}
    (hb : ∀ i, cached i = pack bits (bank i)) (seed : Sparse ℕ) (uses : Sparse δ) :
    mix cached (pack bits seed) uses = pack bits (seed ++ combination bank uses) := by
  induction uses generalizing seed with
  | nil => simp [mix,combination]
  | cons p r ih =>
    change mix cached (add (pack bits seed) (times p.2 (cached p.1))) r =
      pack bits (seed ++ (scale p.2 (bank p.1) ++ combination bank r))
    rw [hb,← pack_scale,← pack_append,ih,List.append_assoc]

/-- Cached sources are checked once. A recipe then needs one scalar
multiplication and one addition of two integers per referenced row. -/
def test (bits : ℕ) (bank : δ → Box) (goal : Box) (recipe : Recipe δ) : Bool :=
  (recipe.factor != 0) &&
    zeroTest bits (mix bank (times recipe.factor goal) recipe.uses)

theorem test_sound (bits : ℕ) {bank : δ → Sparse ℕ} {cached : δ → Box}
    (hb : ∀ i, cached i = pack bits (bank i)) {goal : Sparse ℕ} {box : Box}
    (hg : box = pack bits goal) (r : Recipe δ)
    (ht : test bits cached box r = true) :
    check bank goal r = true := by
  rw [test,hg,← pack_scale,mix_eq bits hb] at ht
  obtain ⟨f,e⟩ := Bool.and_eq_true_iff.mp ht
  exact Bool.and_eq_true_iff.mpr ⟨f,zeroTest_sound _ _ e⟩

def cacheBefore (cache : δ ⊕ Fin n → Box) (i : Fin n) : δ ⊕ Fin i.val → Box :=
  Sum.elim (fun a => cache (.inl a)) (fun j => cache (.inr ⟨j.val,j.isLt.trans i.isLt⟩))

def valid (bits : ℕ) (t : Tape ℕ δ n) (cache : δ ⊕ Fin n → Box) : Prop :=
  ∀ i, test bits (cacheBefore cache i) (cache (.inr i)) (t.steps i) = true

instance (bits : ℕ) (t : Tape ℕ δ n) (cache : δ ⊕ Fin n → Box) :
    Decidable (valid bits t cache) := by
  unfold valid
  infer_instance

theorem valid_sound (bits : ℕ) (t : Tape ℕ δ n) (start : δ → Sparse ℕ)
    (cache : δ ⊕ Fin n → Box)
    (hs : ∀ i, cache i = pack bits (t.allRows start i))
    (ok : valid bits t cache) : t.valid start := by
  intro i
  have hb : ∀ j, cacheBefore cache i j = pack bits (t.before start i j) := by
    rintro (a|l)
    · exact hs (.inl a)
    · exact hs (.inr ⟨l.val,l.isLt.trans i.isLt⟩)
  exact test_sound bits hb (hs (.inr i)) (t.steps i) (ok i)

def rest (r : Round.Row κ) (raw extended : Box) : Box :=
  add (times r.den raw) (times (-1) extended)

def entry (bits : ℕ) (cache : δ → Box) (raw extended : Box)
    (r : Round.Row κ) (e : Recipe δ) : Bool :=
  (0 < r.den) && test bits cache (rest r raw extended) e

theorem entry_sound (bits : ℕ) {bank : δ → Sparse ℕ} {cache : δ → Box}
    (hs : ∀ i, cache i = pack bits (bank i)) {indices : List (κ × ℕ)} {raw : Sparse ℕ}
    {r : Round.Row κ} {e : Recipe δ} {src ext : Box}
    (hu : src = pack bits raw) (hv : ext = pack bits (expand indices r))
    (ok : entry bits cache src ext r e = true) :
    checkEntry bank indices raw r e = true := by
  obtain ⟨d,h⟩ := Bool.and_eq_true_iff.mp ok
  have g : rest r src ext = pack bits (residual indices raw r) := by
    rw [rest,hu,hv,residual,pack_append,pack_scale,pack_scale]
  exact Bool.and_eq_true_iff.mpr ⟨d,test_sound bits hs g e h⟩

end Sic4.Anchor.Elim.Radix

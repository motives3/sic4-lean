import Sic4.AnchorErrorsTransform

/-!
# Verifying linear reductions of the diagram entries

A sparse integer row is a list of graph indices and signed coefficients.
Indices may repeat. The verifier checks a proposed elimination by exact
identities among integer rows, allowing a nonzero common multiplier at
each step. It never needs a basis or a completeness claim.
-/

namespace Sic4.Anchor.Elim
open Finset Round

variable {γ δ : Type*}

abbrev Sparse (α : Type*) := List (α × ℤ)

noncomputable def value (x : γ → ℝ) (r : Sparse γ) : ℝ :=
  (r.map (fun p => (p.2 : ℝ) * x p.1)).sum

def scale (s : ℤ) (r : Sparse γ) : Sparse γ :=
  r.map (fun p => (p.1, s * p.2))

def combination (bank : δ → Sparse γ) (uses : Sparse δ) : Sparse γ :=
  uses.flatMap (fun p => scale p.2 (bank p.1))

theorem value_append (x : γ → ℝ) (r u : Sparse γ) :
    value x (r ++ u) = value x r + value x u := by
  simp [value]

theorem value_scale (x : γ → ℝ) (s : ℤ) (r : Sparse γ) :
    value x (scale s r) = (s : ℝ) * value x r := by
  induction r with
  | nil => simp [value,scale]
  | cons p r ih =>
    simp only [scale,value,List.map_cons,List.sum_cons,Int.cast_mul] at ih ⊢
    rw [ih,mul_add,mul_assoc]

theorem value_combination (x : γ → ℝ) (bank : δ → Sparse γ)
    (h : ∀ i, value x (bank i) = 0) (uses : Sparse δ) :
    value x (combination bank uses) = 0 := by
  induction uses with
  | nil => simp [value,combination]
  | cons p r ih =>
    change value x (scale p.2 (bank p.1) ++ combination bank r) = 0
    rw [value_append,value_scale,h,ih,mul_zero,zero_add]

variable [DecidableEq γ]

def coefficient (r : Sparse γ) (g : γ) : ℤ :=
  (r.map (fun p => if p.1 = g then p.2 else 0)).sum

/-- Only indices appearing in the residual need testing. -/
def cancels (r : Sparse γ) : Bool :=
  r.all fun p => coefficient r p.1 == 0

theorem gather (x : γ → ℝ) (r : Sparse γ) (t : Finset γ) (h : ∀ p ∈ r, p.1 ∈ t) :
    value x r = ∑ g ∈ t, (coefficient r g : ℝ) * x g := by
  induction r with
  | nil => simp [value,coefficient]
  | cons p r ih =>
    have hp := h p (List.mem_cons_self ..)
    have hr := ih fun q hq => h q (List.mem_cons_of_mem _ hq)
    change (p.2 : ℝ) * x p.1 + value x r = _
    rw [hr]
    simp [coefficient,add_mul,sum_add_distrib,ite_mul,hp]

theorem value_zero (x : γ → ℝ) (r : Sparse γ) (hr : cancels r = true) :
    value x r = 0 := by
  let t := (r.map Prod.fst).toFinset
  have ht (p : γ × ℤ) (hp : p ∈ r) : p.1 ∈ t :=
    List.mem_toFinset.mpr (List.mem_map.mpr ⟨p,hp,rfl⟩)
  rw [gather x r t ht]
  apply sum_eq_zero
  intro g hg
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hg)
  have hc : coefficient r p.1 = 0 := eq_of_beq ((List.all_eq_true.mp hr) p hp)
  rw [hc,Int.cast_zero,zero_mul]

/-- A nonzero integer multiple of the requested row must be an
linear combination of rows already proved zero. Use the negatives of
the desired coefficients in the recipe so that the sum cancels. -/
structure Recipe (δ : Type*) where
  factor : ℤ
  uses : Sparse δ

def check (bank : δ → Sparse γ) (goal : Sparse γ) (r : Recipe δ) : Bool :=
  (r.factor != 0) && cancels (scale r.factor goal ++ combination bank r.uses)

theorem check_sound (x : γ → ℝ) (bank : δ → Sparse γ)
    (h : ∀ i, value x (bank i) = 0) (goal : Sparse γ) (r : Recipe δ)
    (test : check bank goal r = true) : value x goal = 0 := by
  obtain ⟨hn,hc⟩ := Bool.and_eq_true_iff.mp test
  have hn' : r.factor ≠ 0 := by simpa using hn
  have z := value_zero x _ hc
  rw [value_append,value_scale,value_combination x bank h,add_zero] at z
  exact (mul_eq_zero.mp z).resolve_left (by exact_mod_cast hn')

variable {n : ℕ}

/-- The indices in each recipe allow the initial rows and the earlier
derived rows. A cycle cannot be encoded. -/
structure Tape (γ δ : Type*) (n : ℕ) where
  rows : Fin n → Sparse γ
  steps : ∀ i : Fin n, Recipe (δ ⊕ Fin i.val)

def Tape.before (t : Tape γ δ n) (start : δ → Sparse γ) (i : Fin n) :
    δ ⊕ Fin i.val → Sparse γ :=
  Sum.elim start (fun j => t.rows ⟨j.val,j.isLt.trans i.isLt⟩)

def Tape.valid (t : Tape γ δ n) (start : δ → Sparse γ) : Prop :=
  ∀ i, check (t.before start i) (t.rows i) (t.steps i) = true

instance (t : Tape γ δ n) (start : δ → Sparse γ) : Decidable (t.valid start) := by
  unfold Tape.valid
  infer_instance

def Tape.allRows (t : Tape γ δ n) (start : δ → Sparse γ) : δ ⊕ Fin n → Sparse γ :=
  Sum.elim start t.rows

theorem Tape.sound (t : Tape γ δ n) (start : δ → Sparse γ)
    (x : γ → ℝ) (hz : ∀ i, value x (start i) = 0)
    (ht : t.valid start) : ∀ i, value x (t.allRows start i) = 0 := by
  rintro (a|⟨i,hi⟩)
  · exact hz a
  change value x (t.rows ⟨i,hi⟩) = 0
  induction i using Nat.strong_induction_on with
  | h i ih =>
    apply check_sound x _ _ _ _ (ht ⟨i,hi⟩)
    rintro (a|j)
    · exact hz a
    · exact ih j.val j.isLt (j.isLt.trans hi)

variable {κ : Type*}

/-- Each pair assigns a graph variable to a parameter. Several graphs
can contribute to a common parameter when their columns agree. -/
noncomputable def grouped [DecidableEq κ] (indices : List (κ × γ))
    (x : γ → ℝ) (a : κ) : ℝ :=
  (indices.map (fun p => if p.1 = a then x p.2 else 0)).sum

def expand (indices : List (κ × γ)) (r : Row κ) : Sparse γ :=
  indices.map (fun p => (p.2, r.coeff p.1))

omit [DecidableEq γ] in
theorem value_expand [Fintype κ] [DecidableEq κ] (indices : List (κ × γ))
    (x : γ → ℝ) (r : Row κ) :
    value x (expand indices r) = ∑ a, (r.coeff a : ℝ) * grouped indices x a := by
  induction indices with
  | nil => simp [value,expand,grouped]
  | cons p tail ih =>
    change (r.coeff p.1 : ℝ) * x p.2 + value x (expand tail r) = _
    rw [ih]
    simp [grouped,mul_add,sum_add_distrib,mul_ite]

/-- Clear the denominator and lift the proposed reduced row back to
the original graph variables. -/
def residual (indices : List (κ × γ)) (raw : Sparse γ) (r : Row κ) : Sparse γ :=
  scale r.den raw ++ scale (-1) (expand indices r)

def checkEntry (bank : δ → Sparse γ) (indices : List (κ × γ)) (raw : Sparse γ)
    (r : Row κ) (e : Recipe δ) : Bool :=
  (0 < r.den) && check bank (residual indices raw r) e

variable [Fintype κ] [DecidableEq κ]

theorem entry_sound (bank : δ → Sparse γ) (indices : List (κ × γ)) (raw : Sparse γ)
    (r : Row κ) (e : Recipe δ) (x : γ → ℝ)
    (hz : ∀ i, value x (bank i) = 0)
    (ok : checkEntry bank indices raw r e = true) :
    Real.sqrt r.rad * value x raw = r.eval (grouped indices x) := by
  obtain ⟨hd,h⟩ := Bool.and_eq_true_iff.mp ok
  have hd' : 0 < r.den := of_decide_eq_true hd
  have d : 0 < (r.den : ℝ) := by exact_mod_cast hd'
  have he := check_sound x bank hz _ e h
  rw [residual,value_append,value_scale,value_scale,value_expand,Int.cast_natCast,
    Int.cast_neg,Int.cast_one,neg_one_mul,← sub_eq_add_neg,sub_eq_zero] at he
  rw [Row.eval,← he,eq_div_iff d.ne']
  ring

variable {β : Type*} {I : β → Type*} {A : Type*} [Fintype A]

/-- A common set of real parameters works for every block and entry.
The proof does not need independence of the original graph sums. -/
theorem Tape.span (t : Tape γ δ n) (start : δ → Sparse γ)
    (indices : List (κ × γ)) (raw : ∀ b, I b → I b → Sparse γ)
    (rows : ∀ b, I b → I b → Row κ) (recipes : ∀ b, I b → I b → Recipe (δ ⊕ Fin n))
    (ht : t.valid start)
    (ok : ∀ b i j, checkEntry (t.allRows start) indices (raw b i j)
      (rows b i j) (recipes b i j) = true)
    (x : γ → ℝ) (hz : ∀ i, value x (start i) = 0)
    (F F₀ : ∀ b, Matrix (I b) A ℂ)
    (queries : ∀ b i j, (realGram (F b) - realGram (F₀ b)) i j =
      Real.sqrt (rows b i j).rad * value x (raw b i j)) :
    ∃ w, ∀ b, realGram (F b) - realGram (F₀ b) = rowMap rows w b := by
  refine ⟨grouped indices x,?_⟩
  intro b
  funext i j
  rw [queries]
  exact entry_sound _ _ _ _ _ _ (t.sound start x hz ht) (ok b i j)

variable [Fintype β] [∀ b, Fintype (I b)]

/-- Pass the checked linear reductions directly to the separation test. -/
theorem Tape.gram_eq (t : Tape γ δ n) (start : δ → Sparse γ)
    (indices : List (κ × γ)) (raw : ∀ b, I b → I b → Sparse γ)
    (rows : ∀ b, I b → I b → Row κ) (recipes : ∀ b, I b → I b → Recipe (δ ⊕ Fin n))
    (ht : t.valid start)
    (ok : ∀ b i j, checkEntry (t.allRows start) indices (raw b i j)
      (rows b i j) (recipes b i j) = true)
    (x : γ → ℝ) (hz : ∀ i, value x (start i) = 0)
    (F F₀ : ∀ b, Matrix (I b) A ℂ)
    (queries : ∀ b i j, (realGram (F b) - realGram (F₀ b)) i j =
      Real.sqrt (rows b i j).rad * value x (raw b i j))
    (e : Integral F₀ rows) :
    ∀ b, realGram (F b) = realGram (F₀ b) :=
  e.gram_eq F (t.span start indices raw rows recipes ht ok x hz F F₀ queries)

end Sic4.Anchor.Elim

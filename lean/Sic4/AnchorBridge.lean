import Sic4.AnchorChain
import Sic4.AnchorGram
import Sic4.AnchorWeights

/-! Reconstruction and the three changes of charge. The finite diagram
tables, ranks and Gram equalities are inputs to this part of the proof. -/
noncomputable section
namespace Sic4.Anchor
open Finset Link

set_option maxHeartbeats 1500000
set_option maxRecDepth 3500

abbrev Samples := Fin 16 × Fin 15 × Fin 14
abbrev BasisLabels := Fin 70

structure Table (n : ℕ) where
  actual : Matrix (Fin n) Samples ℂ
  reference : Matrix (Fin n) Samples ℂ
  reps : Matrix (Fin n) BasisLabels ℂ
  cover : covers reps reference
  reflected : ∀ p, ∃ r : BasisLabels, ∃ z : ℂ, ∀ i, star (reference i p) = z * reps i r
  left : Matrix BasisLabels (Fin n) ℂ
  inv : left * reps = 1
  gram : realGram actual = realGram reference

variable {n m d : ℕ}

def Table.coeff (t : Table n) (p : Samples) : Coeff := fun j => (t.left * t.actual) j p

theorem Table.expand (t : Table n) (i : Fin n) (p : Samples) :
    t.actual i p = ∑ j, t.reps i j * t.coeff p j := by
  have eq := reconstruct t.reps t.actual
    (transfer_rows t.reps t.reference t.actual t.cover t.reflected t.gram) t.left t.inv
  exact congrFun (congrFun eq i) p

/-- A common set of rows after adding one directed edge. -/
structure Step (d : ℕ) (u : Table n) (v : Table m) (p : Samples)
    (z : Coeff) (s : ℂ) where
  src : Fin d → Fin n
  dst : Fin d → Fin m
  inj : Function.Injective (fun w : Coeff => fun i => ∑ j, u.reps (src i) j * w j)
  refEq : ∀ i j, v.reps (dst i) j = u.reps (src i) j * z j
  actualEq : ∀ i, v.actual (dst i) p = s * u.actual (src i) p

theorem Step.transfer {u : Table n} {v : Table m} {p : Samples}
    {z : Coeff} {s : ℂ} (e : Step d u v p z s) :
    Matches d (u.coeff p) (v.coeff p) z s := by
  refine ⟨fun i j => u.reps (e.src i) j,e.inj,?_⟩
  intro i
  simp_rw [← e.refEq]
  rw [← v.expand,← u.expand,e.actualEq]

/-- A linear combination of rows valid on the input and reference. -/
def RowValue (t : Table n) (p : Samples) (a : ℂ) (b : Coeff) : Prop :=
  ∃ l : Fin n → ℂ, (∑ i, l i * t.actual i p) = a ∧
    ∀ j, (∑ i, l i * t.reps i j) = b j

theorem RowValue.apply {t : Table n} {p : Samples} {a : ℂ} {b : Coeff}
    (h : RowValue t p a b) : a = ∑ j, b j * t.coeff p j := by
  obtain ⟨l,hl,e⟩ := h
  rw [← hl]
  simp_rw [t.expand, mul_sum, ← mul_assoc, ← e, sum_mul]
  exact sum_comm

structure Evidence (S : SIC) where
  reps : Reps
  order : Triple → Samples
  zero : Table 242
  one : Table 222
  two : Table 222
  first : ∀ p : Triple, Step 145 zero one (order p)
    (fun j => edge standard (reps j).a (reps j).b) (edge S p.a p.b)
  second : ∀ p : Triple, Step 128 one two (order p)
    (fun j => edge standard (reps j).b (reps j).c) (edge S p.b p.c)
  third : ∀ p : Triple, Step 145 two zero (order p)
    (fun j => edge standard (reps j).c (reps j).a) (edge S p.c p.a)
  left : ∀ p : Triple, RowValue zero (order p) (weight S p.a p.b)
    (fun j => weight standard (reps j).a (reps j).b)
  right : ∀ p : Triple, RowValue zero (order p) (weight S p.b p.c)
    (fun j => weight standard (reps j).b (reps j).c)
  total : (∑ a, ∑ b ∈ univ.erase a, weight S a b) =
    ∑ a, ∑ b ∈ univ.erase a, weight standard a b

theorem Evidence.standard {S : SIC} (e : Evidence S) : S.IsStandard := by
  refine chain_standard (fun p => ⟨e.reps,⟨?_⟩⟩) (supported_of_sum S e.total)
  exact ⟨e.zero.coeff (e.order p), e.one.coeff (e.order p), e.two.coeff (e.order p),
    (e.first p).transfer, (e.second p).transfer, (e.third p).transfer,
    (e.left p).apply, (e.right p).apply⟩

end Sic4.Anchor

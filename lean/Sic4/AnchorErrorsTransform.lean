import Sic4.AnchorBounded
import Mathlib.Tactic.FieldSimp

/-!
# Dyadic parameter change

Each reduced entry is a rational row multiplied by the square root
of one integer (either 1 or 5 in the application). Denominators are
cleared row by row. The additional shift compensates for computing
the same row only once at the largest requested diagonal scale.
-/

namespace Sic4.Anchor.Round
open Finset

/-- An integer linear form, multiplied by a common scalar. -/
structure Row (κ : Type*) where
  rad : ℕ
  den : ℕ
  coeff : κ → ℤ

variable {β : Type*} {I : β → Type*} {κ : Type*} [Fintype κ]

def numerator (upper lower : κ → κ → ℤ) (i j : κ) :=
  upper i j * 2^48 + lower i j

def Row.dot (r : Row κ) (N : κ → κ → ℤ) (a : κ) :=
  ∑ l, r.coeff l * N l a

/-- Integer numerator at precision 40, after the two diagonal scales. -/
def Row.scaled (r : Row κ) (N : κ → κ → ℤ) (s t top : ℕ) (a : κ) :=
  cutScaled r.rad (r.dot N a) (r.den * 2^(56-top)) (2^(top-(s+t)))

noncomputable section

def Row.eval (r : Row κ) (v : κ → ℝ) :=
  Real.sqrt r.rad * (∑ l, (r.coeff l : ℝ) * v l) / r.den

def change (N : κ → κ → ℤ) : Module.End ℝ (κ → ℝ) where
  toFun := fun v i => ∑ j, (N i j : ℝ) / 2^96 * v j
  map_add' := by
    intro x y
    funext i
    simp only [Pi.add_apply, mul_add, sum_add_distrib]
  map_smul' := by
    intro z x
    funext i
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, mul_sum]
    exact sum_congr rfl fun _ _ => by ring

def rowMap (rows : ∀ b, I b → I b → Row κ) : (κ → ℝ) →ₗ[ℝ] (∀ b, I b → I b → ℝ) where
  toFun := fun v b i j => (rows b i j).eval v
  map_add' := by
    intro x y
    funext b i j
    simp only [Row.eval, Pi.add_apply, mul_add, sum_add_distrib, add_div]
  map_smul' := by
    intro z x
    funext b i j
    simp only [Row.eval, Pi.smul_apply, RingHom.id_apply, smul_eq_mul]
    rw [show (∑ l, ((rows b i j).coeff l : ℝ) * (z*x l)) =
        z * ∑ l, ((rows b i j).coeff l : ℝ) * x l by
          rw [mul_sum]
          exact sum_congr rfl fun _ _ => by ring]
    ring

variable [DecidableEq κ]

theorem change_single (N : κ → κ → ℤ) (a i : κ) :
    change N (Pi.single a 1) i = (N i a : ℝ) / 2^96 := by
  simp [change,Pi.single_apply]

theorem Row.eval_single (r : Row κ) (N : κ → κ → ℤ) (a : κ) :
    r.eval (change N (Pi.single a 1)) =
      Real.sqrt r.rad * ((r.dot N a : ℝ) / 2^96) / r.den := by
  simp only [Row.eval,change_single,Row.dot,Int.cast_sum,Int.cast_mul,sum_div,mul_div_assoc]

private theorem shift_eq (x : ℝ) (s t top : ℕ) (hs : s + t ≤ top) (ht : top ≤ 56)
    (d : ℕ) (hd : 0 < d) :
    2^s * (x / 2^96 / d) * 2^t =
      x / ((d : ℝ) * 2^(56-top) * 2^(top-(s+t))) / 2^40 := by
  have he : (2 : ℝ)^s * 2^t * 2^(56-top) * 2^(top-(s+t)) * 2^40 = 2^96 := by
    rw [← pow_add,← pow_add,← pow_add,← pow_add]
    congr 1
    omega
  rw [← he]
  have dp : (0 : ℝ) < d := by exact_mod_cast hd
  field_simp

theorem Row.scaled_cut (r : Row κ) (N : κ → κ → ℤ) (s t top : ℕ)
    (hd : 0 < r.den) (hs : s + t ≤ top) (ht : top ≤ 56) (a : κ) :
    ScaledCut (2^s * r.eval (change N (Pi.single a 1)) * 2^t)
      (r.scaled N s t top a) := by
  refine ⟨r.rad,r.dot N a,r.den * 2^(56-top),2^(top-(s+t)),
    Nat.mul_pos hd (by positivity),by positivity,?_,rfl⟩
  rw [Row.eval_single,← mul_div_assoc (Real.sqrt r.rad) (r.dot N a : ℝ) (2^96),
    shift_eq _ s t top hs ht _ hd]
  push_cast
  rfl

def diagonalScale (shift : ∀ b, I b → ℕ) (b : β) (i : I b) : ℤ := 2^(shift b i)

theorem scaledEntry_cut (rows : ∀ b, I b → I b → Row κ) (N : κ → κ → ℤ)
    (shift : ∀ b, I b → ℕ) (top : ∀ b, I b → I b → ℕ)
    (hd : ∀ b i j, 0 < (rows b i j).den)
    (hs : ∀ b i j, shift b i + shift b j ≤ top b i j)
    (ht : ∀ b i j, top b i j ≤ 56) (b : β) (i j : I b) (a : κ) :
    ScaledCut
      (scaledEntry (fun c l => (diagonalScale shift c l : ℝ)) (rowMap rows) (change N) b i j a)
      ((rows b i j).scaled N (shift b i) (shift b j) (top b i j) a) := by
  unfold diagonalScale
  push_cast
  exact (rows b i j).scaled_cut N _ _ _ (hd b i j) (hs b i j) (ht b i j) a

end

/-- All input numerators for the two compression products. -/
def scaledRows (rows : ∀ b, I b → I b → Row κ) (N : κ → κ → ℤ)
    (shift : ∀ b, I b → ℕ) (top : ∀ b, I b → I b → ℕ)
    (b : β) (i j : I b) (a : κ) :=
  (rows b i j).scaled N (shift b i) (shift b j) (top b i j) a

variable {A : Type*} [Fintype β] [DecidableEq κ] [∀ b, Fintype (I b)]

/-- A witness over explicit rational rows. The kernel checks still
use the exact complex reference data. The compression tests are integer
comparisons using the change-of-parameters numerators directly. -/
structure Integral (F₀ : ∀ b, Matrix (I b) A ℂ) (rows : ∀ b, I b → I b → Row κ) where
  n : β → ℕ
  r : β → ℕ
  V : ∀ b, Matrix (I b) (Fin 70) ℂ
  shift : ∀ b, I b → ℕ
  top : ∀ b, I b → I b → ℕ
  Y : ∀ b, I b → Fin (n b) → ℤ
  N : κ → κ → ℤ
  kernels : ∀ b, Correction.KernelCheck (Fin (r b)) (V b) (F₀ b) (diagonalScale shift b) (Y b)
  blocks : Fintype.card β ≤ 12
  params : Fintype.card κ ≤ 539
  nrows : ∀ b, Fintype.card (I b) ≤ 242
  cols : ∀ b, n b ≤ 242
  size : Fintype.card (Σ b, Fin (n b)) ≤ 676
  den : ∀ b i j, 0 < (rows b i j).den
  lower : ∀ b i j, shift b i + shift b j ≤ top b i j
  upper : ∀ b i j, top b i j ≤ 56
  small : ∀ b, kernelGram (Y b) ≤ (40 * 2^40)^2
  scale : ∀ b, estimate (scaledRows rows N shift top b) ≤ (512 * 2^12)^2
  gram : 16 * gramNumerator (fun b => rounded (Y b) (scaledRows rows N shift top b)) ≤ 2^96
  trace : 16 * traceNumerator (fun b => rounded (Y b) (scaledRows rows N shift top b)) ≤ 2^48

variable {F₀ : ∀ b, Matrix (I b) A ℂ} {rows : ∀ b, I b → I b → Row κ}

noncomputable def Integral.toBounded (e : Integral F₀ rows) : Bounded F₀ (rowMap rows) where
  n := e.n
  r := e.r
  V := e.V
  d := diagonalScale e.shift
  Y := e.Y
  H := scaledRows rows e.N e.shift e.top
  T := change e.N
  kernels := e.kernels
  blocks := e.blocks
  params := e.params
  rows := e.nrows
  cols := e.cols
  size := e.size
  small := e.small
  scale := e.scale
  entries := scaledEntry_cut rows e.N e.shift e.top e.den e.lower e.upper
  gram := e.gram
  trace := e.trace

theorem Integral.gram_eq [Fintype A] (e : Integral F₀ rows)
    (F : ∀ b, Matrix (I b) A ℂ)
    (span : ∃ w, ∀ b, realGram (F b) - realGram (F₀ b) = rowMap rows w b) :
    ∀ b, realGram (F b) = realGram (F₀ b) :=
  e.toBounded.gram_eq F span

end Sic4.Anchor.Round

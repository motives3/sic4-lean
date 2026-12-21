import Sic4.AnchorRank
import Sic4.AnchorChain
import Mathlib.Algebra.Field.ZMod

/-! Walsh expressions with powers of four as denominators. A common
power of four clears the denominators of any finite array. -/
noncomputable section
namespace Sic4.Anchor

open Link.WalshCheck
open Matrix
open scoped Matrix

set_option maxHeartbeats 1500000
set_option maxRecDepth 3500

/-- An integral numerator represents both the complex number and its
modular evaluation after multiplication by the same power of four. -/
def Reduces (z : ℂ) (w : ZMod 181) : Prop :=
  ∃ n : ℕ, ∃ a : C, evalC a = 4^n * z ∧ mod181 a = 4^n * w

namespace Reduces

theorem zero : Reduces 0 0 := by
  refine ⟨0, 0, ?_, by decide +kernel⟩
  apply Complex.ext <;> norm_num [evalC,evalR,evalQ]

theorem one : Reduces 1 1 := by
  refine ⟨0, intC 1, ?_, by decide +kernel⟩
  apply Complex.ext <;> norm_num [evalC,evalR,evalQ,intC]

variable {x y : ℂ} {a b : ZMod 181}

private theorem raise_power (h : Reduces x a) :
    ∃ n : ℕ, ∀ m : ℕ, n ≤ m → ∃ z : C,
      evalC z = 4^m * x ∧ mod181 z = 4^m * a := by
  obtain ⟨n,z,hx,ha⟩ := h
  refine ⟨n, fun m hm => ?_⟩
  induction m, hm using Nat.le_induction with
  | base => exact ⟨z,hx,ha⟩
  | succ m hm ih =>
    obtain ⟨u,ux,ua⟩ := ih
    refine ⟨mulC (intC 4) u, ?_, ?_⟩
    · have h4 : evalC (intC 4) = 4 := by
        apply Complex.ext <;> norm_num [evalC,evalR,evalQ,intC]
      rw [valC_mul, h4, ux, pow_succ', mul_assoc]
    · rw [mod181_mul, show mod181 (intC 4) = 4 by decide +kernel, ua, pow_succ', mul_assoc]

theorem add (h : Reduces x a) (k : Reduces y b) : Reduces (x+y) (a+b) := by
  obtain ⟨n,u⟩ := h.raise_power
  obtain ⟨m,v⟩ := k.raise_power
  obtain ⟨s,hx,ha⟩ := u (max n m) (le_max_left _ _)
  obtain ⟨t,hy,hb⟩ := v (max n m) (le_max_right _ _)
  exact ⟨max n m, s+t, by rw [valC_add, hx, hy, mul_add],
    by rw [mod181_add, ha, hb, mul_add]⟩

theorem mul (h : Reduces x a) (k : Reduces y b) : Reduces (x*y) (a*b) := by
  obtain ⟨n,s,hx,ha⟩ := h
  obtain ⟨m,t,hy,hb⟩ := k
  exact ⟨n+m, mulC s t, by rw [valC_mul, hx, hy, pow_add, mul_mul_mul_comm],
    by rw [mod181_mul, ha, hb, pow_add, mul_mul_mul_comm]⟩

theorem pow (h : Reduces x a) (n : ℕ) : Reduces (x^n) (a^n) := by
  induction n with
  | zero => rw [pow_zero,pow_zero]; exact one
  | succ n ih => rw [pow_succ,pow_succ]; exact ih.mul h

theorem sum_finset {I : Type*} {f : I → ℂ} {g : I → ZMod 181}
    (s : Finset I) (h : ∀ i, Reduces (f i) (g i)) :
    Reduces (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty,Finset.sum_empty]; exact zero
  | @insert i s hi ih => rw [Finset.sum_insert hi,Finset.sum_insert hi]; exact (h i).add ih

theorem sum {I : Type*} [Fintype I] {f : I → ℂ} {g : I → ZMod 181}
    (h : ∀ i, Reduces (f i) (g i)) : Reduces (∑ i, f i) (∑ i, g i) :=
  sum_finset Finset.univ h

/-- The factor 4 is invertible modulo 181. Adjust the modular left inverse
by the reciprocal of the common scale before lifting the determinant. -/
theorem lift {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]
    {M : Matrix I J ℂ} {A : Matrix I J (ZMod 181)}
    (h : ∀ i j, Reduces (M i j) (A i j)) (B : Matrix J I (ZMod 181))
    (left : B * A = 1) : Function.Injective M.mulVec := by
  letI : Fact (Nat.Prime 181) := ⟨by decide⟩
  choose n hn using fun i j => (h i j).raise_power
  let m := Finset.univ.sup fun i => Finset.univ.sup (n i)
  have bound (i : I) (j : J) : n i j ≤ m :=
    (Finset.le_sup (f := n i) (Finset.mem_univ j)).trans
      (Finset.le_sup (f := fun i => Finset.univ.sup (n i)) (Finset.mem_univ i))
  choose t ht using fun i j => hn i j m (bound i j)
  let X : Matrix I J C := Matrix.of t
  let d : ZMod 181 := 4^m
  have nz : d ≠ 0 := pow_ne_zero m (by decide : (4 : ZMod 181) ≠ 0)
  have hx : X.map mod181 = d • A := Matrix.ext fun i j => (ht i j).2
  refine lift_rank X M (4^m) (fun i j => (ht i j).1) (d⁻¹ • B) ?_
  rw [hx, Matrix.smul_mul, Matrix.mul_smul, left, inv_smul_smul₀ nz]

end Reduces

open Walsh in
private theorem normalized : -1 + Real.sqrt 5 = 4 * Real.sqrt 5 * normalizer^2 := by
  have h := normalizer_eq
  rw [amplitude_eq] at h
  linear_combination (1 - Real.sqrt 5) * h +
    normalizer^2 * Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)

/-- The normalized Gram entry is (√5 − 1)/4 times the unnormalized
Walsh inner product, including diagonal entries. -/
theorem reduces_edge (i j : Label) :
    Reduces (edge standard i j) (97 * mod181 (entry i j)) := by
  let k : C := (((-1,1),0),0)
  refine ⟨1,mulC k (entry i j),?_,?_⟩
  · have hk : evalC k = ((-1 + Real.sqrt 5 : ℝ) : ℂ) := by
      apply Complex.ext <;> norm_num [k,evalC,evalR,evalQ]
    have h : Flow.g standard i j =
        ((Walsh.normalizer^2 : ℝ) : ℂ) * evalC (entry i j) := by
      rw [val_entry]
      exact Walsh.scale_overlap _ _ _
    rw [valC_mul, hk, normalized, edge, h, pow_one]
    push_cast
    ring
  · have hk : mod181 k = 4 * 97 := by decide +kernel
    rw [mod181_mul, hk, pow_one, mul_assoc]

end Sic4.Anchor

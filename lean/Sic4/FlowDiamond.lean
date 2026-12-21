import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Algebra.Order.Group.Int
import Mathlib.Data.Fintype.Prod
import Mathlib.SetTheory.Cardinal.Finite

/-! Integer exponents for two distinguished Laurent variables. -/
namespace Sic4.Flow

theorem abs_add_abs (i j : ℤ) :
    |i| + |j| = max |i + j| |i - j| := by
  simp only [abs_eq_max_neg]
  omega

/-- Translating the chosen term to the leading exponents cannot increase the
total length. Ties require the same value of the first ordering coordinate. -/
theorem diamond_compare (n m r d dp dq : ℤ)
    (nm : n ≥ m) (mr : m > r) (hr : r ≥ 0)
    (hd : |d| ≤ r) (lp : -2 * (n + m - r) < dp) (up : dp ≤ 0)
    (hq : |dq| < 2 * (m - r)) :
    max |n + m + dp - d| |n - m + dq| + d ≤ n + m ∧
      (max |n + m + dp - d| |n - m + dq| + d = n + m ↔ dp = 0) := by
  simp only [abs_eq_max_neg] at *
  omega

/-- The two principal exponents for a fixed sum of auxiliary exponents. -/
def Diamond (a b : ℕ) (u : ℤ) :=
  {ij : ℤ × ℤ // 0 ≤ ij.1 + ij.2 + u ∧ ij.1 + ij.2 + u < 2 * (a : ℤ) ∧
    0 ≤ ij.1 - ij.2 ∧ ij.1 - ij.2 < 2 * (b : ℤ)}

/-- Parameterize by the first coordinate and the quotient of the second by
two. Its missing parity bit is determined by the first coordinate and u. -/
def diamondEquiv (a b : ℕ) (u : ℤ) :
    Diamond a b u ≃ Fin (2 * a) × Fin b where
  toFun x := by
    rcases x with ⟨⟨i,j⟩, h⟩
    exact (⟨(i + j + u).toNat, by omega⟩, ⟨((i - j) / 2).toNat, by omega⟩)
  invFun x := by
    rcases x with ⟨⟨p,hp⟩, ⟨q,hq⟩⟩
    exact ⟨(((p : ℤ) - u + 1) / 2 + q, ((p : ℤ) - u) / 2 - q), by omega⟩
  left_inv x := by
    rcases x with ⟨⟨i,j⟩, h⟩
    apply Subtype.ext
    apply Prod.ext <;> dsimp <;> omega
  right_inv x := by
    rcases x with ⟨⟨p,hp⟩, ⟨q,hq⟩⟩
    apply Prod.ext <;> apply Fin.ext <;> dsimp <;> omega

theorem diamond_card (a b : ℕ) (u : ℤ) :
    Nat.card (Diamond a b u) = 2 * a * b := by
  rw [Nat.card_congr (diamondEquiv a b u), Nat.card_eq_fintype_card,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

instance (a b : ℕ) (u : ℤ) : Fintype (Diamond a b u) :=
  Fintype.ofEquiv _ (diamondEquiv a b u).symm

/-- Count all tests, allowing an arbitrary offset for each auxiliary point. -/
theorem diamond_aux_card {E : Type} [Fintype E] (a b : ℕ) (l : E → ℕ)
    (u : (∀ k, Fin (l k + 1)) → ℤ) :
    Nat.card (Σ w : (∀ k, Fin (l k + 1)), Diamond a b (u w)) =
      2 * a * b * ∏ k, (l k + 1) := by
  classical
  rw [Nat.card_sigma]
  simp only [diamond_card, Finset.sum_const, Finset.card_univ,
    Fintype.card_pi, Fintype.card_fin]
  exact Nat.mul_comm _ _

/-- Translate a test with offset u by the chosen test with offset v.
The first ordering coordinate detects all ties in the norm. -/
theorem diamond_translate (n m r u v : ℤ)
    (nm : n ≥ m) (mr : m > r) (hr : r ≥ 0)
    (x : Diamond (n + m - r).toNat (m - r).toNat u)
    (y : Diamond (n + m - r).toNat (m - r).toNat v)
    (hd : |u - v| ≤ r) (hp : x.val.1 + x.val.2 + u ≤ y.val.1 + y.val.2 + v) :
    |n + x.val.1 - y.val.1| + |m + x.val.2 - y.val.2| + u ≤ n + m + v ∧
    (|n + x.val.1 - y.val.1| + |m + x.val.2 - y.val.2| + u = n + m + v ↔
      x.val.1 + x.val.2 + u = y.val.1 + y.val.2 + v) := by
  rcases x with ⟨⟨i,j⟩, hx⟩
  rcases y with ⟨⟨k,l⟩, hy⟩
  dsimp at *
  have h := diamond_compare n m r (u-v) (i+j+u-(k+l+v)) (i-j-(k-l))
    nm mr hr hd (by omega) (by omega) (by rw [abs_lt]; omega)
  rw [abs_add_abs, show n + i - k + (m + j - l) = n + m + (i+j+u-(k+l+v)) - (u-v) by omega,
    show n + i - k - (m + j - l) = n - m + (i-j-(k-l)) by omega]
  omega

end Sic4.Flow

import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.CharP.Defs
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Arithmetic for the inverse witnesses. The four base-three digits
of a natural number are the coefficients in the basis 1,x,x²,x³.
The only polynomial reduction used here is x⁴ = x² + 1. -/

namespace Sic4.Walsh.Cert
variable {F : Type} [Field F] [CharP F 3] {x i : F}

def d0 (a : ℕ) := a % 3
def d1 (a : ℕ) := a / 3 % 3
def d2 (a : ℕ) := a / 9 % 3
def d3 (a : ℕ) := a / 27 % 3
def pack (a b c d : ℕ) := a%3 + b%3*3 + c%3*9 + d%3*27
def plus (a b : ℕ) :=
  pack (d0 a + d0 b) (d1 a + d1 b) (d2 a + d2 b) (d3 a + d3 b)
def times (a b : ℕ) :=
  let p4 := d1 a*d3 b + d2 a*d2 b + d3 a*d1 b
  let p5 := d2 a*d3 b + d3 a*d2 b
  let p6 := d3 a*d3 b
  pack (d0 a*d0 b + p4 + p6)
    (d0 a*d1 b + d1 a*d0 b + p5)
    (d0 a*d2 b + d1 a*d1 b + d2 a*d0 b + p4 + 2*p6)
    (d0 a*d3 b + d1 a*d2 b + d2 a*d1 b + d3 a*d0 b + p5)

def eval (x : F) (a : ℕ) : F :=
  d0 a + d1 a*x + d2 a*x^2 + d3 a*x^3

theorem three_zero (F : Type) [Field F] [CharP F 3] : (3 : F) = 0 := by
  simpa using CharP.cast_eq_zero F 3

private theorem cast_mod (a : ℕ) : ((a % 3 : ℕ) : F) = (a : F) := by
  have h := congrArg (fun n : ℕ => (n : F)) (Nat.mod_add_div a 3)
  simpa [three_zero F] using h

theorem eval_pack (x : F) (a b c d : ℕ) :
    eval x (pack a b c d) = a + b*x + c*x^2 + d*x^3 := by
  have h0 : d0 (pack a b c d) = a%3 := by unfold d0 pack; omega
  have h1 : d1 (pack a b c d) = b%3 := by unfold d1 pack; omega
  have h2 : d2 (pack a b c d) = c%3 := by unfold d2 pack; omega
  have h3 : d3 (pack a b c d) = d%3 := by unfold d3 pack; omega
  rw [eval, h0, h1, h2, h3]
  simp only [cast_mod]

theorem eval_plus (x : F) (a b : ℕ) : eval x (plus a b) = eval x a + eval x b := by
  rw [plus, eval_pack, eval, eval]
  push_cast
  ring

theorem quartic (hi : i ^ 2 = -1) (hx : x ^ 2 = 2 + i) : x ^ 4 = x ^ 2 + 1 := by
  rw [show 4 = 2 * 2 from rfl, pow_mul, hx]
  linear_combination hi + i * three_zero F

set_option maxHeartbeats 600000 in
theorem eval_times (q : x ^ 4 = x ^ 2 + 1) (a b : ℕ) :
    eval x (times a b) = eval x a * eval x b := by
  unfold times
  rw [eval_pack, eval, eval]
  push_cast
  generalize (d0 a : F) = a₀
  generalize (d1 a : F) = a₁
  generalize (d2 a : F) = a₂
  generalize (d3 a : F) = a₃
  generalize (d0 b : F) = b₀
  generalize (d1 b : F) = b₁
  generalize (d2 b : F) = b₂
  generalize (d3 b : F) = b₃
  linear_combination -(a₁*b₃ + a₂*b₂ + a₃*b₁ + (a₂*b₃+a₃*b₂)*x + a₃*b₃*(x^2+1)) * q

omit [CharP F 3] in
theorem eval_zero (x : F) : eval x 0 = 0 := by norm_num [eval,d0,d1,d2,d3]
omit [CharP F 3] in
theorem eval_one (x : F) : eval x 1 = 1 := by norm_num [eval,d0,d1,d2,d3]

end Sic4.Walsh.Cert

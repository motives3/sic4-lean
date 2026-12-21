import Sic4.StarRoot

/-! A rational version of the marked equations. The positive square root
does not occur in the test. Its sign follows from the physical bound. -/

noncomputable section
namespace Sic4.Link
open Finset

def testPair (r p : ℝ) : ℝ := 5*p*(p-3) + 72 - 18*r*(p-2)

def testTerm (r y p : ℝ) : ℝ :=
  5*(5*y^3 + y/2)*p + 30*y - r*(12*(5*y^3 + y/2) + 5*y*p/2)

def testGoal (r p : ℝ) : ℝ := (r*(13*p+21) - 25*p - 69) / 2

def rationalTest (S : SIC) (a : Label) : Prop :=
  (rootValue S a)^2 = 5 ∧
  (∀ b, a ≠ b → testPair (rootValue S a) (offset S a b) = 0) ∧
  (∀ b, a ≠ b →
    (∑ k ∈ away a b, testTerm (rootValue S a) (raw S a b k) (offset S a k)) =
      testGoal (rootValue S a) (offset S a b))

theorem testPair_eq (S : SIC) (a b : Label) :
    testPair (Real.sqrt 5) (offset S a b) = weight S a b * (weight S a b - mass) := by
  rw [scaled_weight,testPair,mass]
  linear_combination -(offset S a b * (offset S a b - 3)) *
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)

theorem testTerm_eq (S : SIC) (a b k : Label) :
    testTerm (Real.sqrt 5) (raw S a b k) (offset S a k) = peak (x S a b k) * weight S a k := by
  have sq := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
  have f : peak (x S a b k) =
      Real.sqrt 5 * (5 * (raw S a b k)^3 + raw S a b k/2) - 5 * raw S a b k/2 := by
    rw [peak,scaled_raw,g]
    linear_combination (Real.sqrt 5 * (raw S a b k)^3 - raw S a b k/2) * sq
  rw [f,scaled_weight,testTerm]
  linear_combination -((5 * (raw S a b k)^3 + raw S a b k/2) * offset S a k) * sq

theorem testGoal_eq (S : SIC) (a b : Label) :
    testGoal (Real.sqrt 5) (offset S a b) =
      (2 * peak 1 - slope) * weight S a b + slope * mass := by
  have eq : slope = (3 * Real.sqrt 5 - 7) / 2 := by
    unfold slope g
    linear_combination ((Real.sqrt 5 - 5) / 8) * Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
  rw [testGoal,peak_top,eq,scaled_weight,mass,g]
  linear_combination ((5 * offset S a b - 9) / 2) * Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)

theorem rational_iff (S : SIC) (a : Label) : rationalTest S a ↔ S.IsStandard := by
  have conv (h : rootValue S a = Real.sqrt 5) : rationalTest S a ↔ S.IsStandard := by
    rw [← one_mark_iff S a]
    simp only [rationalTest,h,Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5),true_and,
      testPair_eq,testTerm_eq,testGoal_eq,binary,balance,action]
  constructor
  · intro test
    have e : rootValue S a = Real.sqrt 5 := by
      conv_rhs => rw [← test.1]
      exact (Real.sqrt_sq (root_pos S a).le).symm
    exact (conv e).mp test
  · intro h
    exact (conv (root_standard h a)).mpr h

end Sic4.Link

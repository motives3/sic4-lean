import Sic4.LinkScore

/-! Three changes of charge around an ordered triangle. The coefficients
live on a single list of reference representatives in all three steps. -/

noncomputable section
namespace Sic4.Anchor
open Finset Link

structure Triple where
  a : Label
  b : Label
  c : Label
  ab : a ≠ b
  ac : a ≠ c
  bc : b ≠ c

def edge (S : SIC) (a b : Label) : ℂ := (Real.sqrt 5 : ℂ) * Flow.g S a b

theorem cycle (S : SIC) (a b c : Label) :
    edge S a b * edge S b c * edge S c a = phase S a b c := by
  have sq : (Real.sqrt 5 : ℂ)^2 = 5 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
  unfold edge phase
  linear_combination ((Real.sqrt 5 : ℂ) * Flow.g S a b * Flow.g S b c * Flow.g S c a) * sq

abbrev Coeff := Fin 70 → ℂ

/-- Injectivity on common rows and the pointwise product identities. -/
def Matches (n : ℕ) (u v z : Coeff) (s : ℂ) : Prop :=
  ∃ A : Fin n → Fin 70 → ℂ,
    Function.Injective (fun w : Coeff => fun i => ∑ j, A i j * w j) ∧
    ∀ i, (∑ j, (A i j * z j) * v j) = s * ∑ j, A i j * u j

theorem Matches.move {n : ℕ} {u v z : Coeff} {s : ℂ} (h : Matches n u v z s)
    (j : Fin 70) : z j * v j = s * u j := by
  obtain ⟨A,inj,eq⟩ := h
  have rel : (fun r => z r * v r) = (fun r => s * u r) := by
    apply inj
    funext i
    calc
      _ = ∑ j, (A i j * z j) * v j := sum_congr rfl fun j _ => (mul_assoc _ _ _).symm
      _ = _ := by
        rw [eq i, mul_sum]
        exact sum_congr rfl fun j _ => by ring
  exact congrFun rel j

abbrev Reps := Fin 70 → Triple

structure Chain (S : SIC) (p : Triple) (R : Reps) where
  u : Coeff
  v : Coeff
  w : Coeff
  first : Matches 145 u v (fun j => edge standard (R j).a (R j).b) (edge S p.a p.b)
  second : Matches 128 v w (fun j => edge standard (R j).b (R j).c) (edge S p.b p.c)
  third : Matches 145 w u (fun j => edge standard (R j).c (R j).a) (edge S p.c p.a)
  left : (weight S p.a p.b : ℂ) =
    ∑ j, (weight standard (R j).a (R j).b : ℂ) * u j
  right : (weight S p.b p.c : ℂ) =
    ∑ j, (weight standard (R j).b (R j).c : ℂ) * u j

variable {S : SIC} {p : Triple} {R : Reps}

theorem Chain.same_phase (d : Chain S p R) (j : Fin 70) (nz : d.u j ≠ 0) :
    phase standard (R j).a (R j).b (R j).c = phase S p.a p.b p.c := by
  rw [← cycle,← cycle]
  have e1 := d.first.move j
  have e2 := d.second.move j
  have e3 := d.third.move j
  apply mul_right_cancel₀ nz
  linear_combination (edge standard (R j).a (R j).b * edge standard (R j).b (R j).c)*e3 +
    (edge standard (R j).a (R j).b * edge S p.c p.a)*e2 +
    (edge S p.b p.c * edge S p.c p.a)*e1

theorem reference_equation (p : Triple) :
    cut (x standard p.a p.b p.c) * (weight standard p.a p.b -
      x standard p.a p.b p.c * weight standard p.b p.c) = 0 := by
  rw [weight_standard _ _ p.ab,weight_standard _ _ p.bc]
  by_cases u : (Walsh.decode p.a).1 = (Walsh.decode p.b).1
  · have eq := standard_block _ _ _ p.ab p.ac p.bc u
    by_cases v : (Walsh.decode p.b).1 = (Walsh.decode p.c).1
    · rw [if_pos v] at eq
      rw [if_pos u,if_pos v,eq,one_mul,sub_self,mul_zero]
    · rw [if_neg v] at eq
      rw [eq,zero_mul]
  rw [if_neg u]
  by_cases v : (Walsh.decode p.b).1 = (Walsh.decode p.c).1
  · have eq := standard_block _ _ _ p.bc p.ab.symm p.ac.symm v
    rw [if_neg (fun w => u (v.trans w).symm),← x_cyclic standard p.a p.b p.c] at eq
    rw [eq,zero_mul]
  rw [if_neg v,mul_zero,sub_self,mul_zero]

theorem Chain.equation (d : Chain S p R) :
    cut (x S p.a p.b p.c) * (weight S p.a p.b -
      x S p.a p.b p.c * weight S p.b p.c) = 0 := by
  apply Complex.ofReal_injective
  push_cast
  rw [d.left,d.right,mul_sum,← sum_sub_distrib,mul_sum]
  refine sum_eq_zero fun j _ => ?_
  by_cases nz : d.u j = 0
  · simp [nz]
  have h : x S p.a p.b p.c = x standard (R j).a (R j).b (R j).c :=
    congrArg Complex.re (d.same_phase j nz).symm
  rw [h]
  have e := congrArg Complex.ofReal (reference_equation (R j))
  push_cast at e
  linear_combination d.u j * e

theorem chain_standard (h : ∀ p : Triple, ∃ R : Reps, Nonempty (Chain S p R))
    (nz : supported (weight S)) : S.IsStandard := by
  refine equations.standard (w := weight S) ?_ nz
  intro a b c ab ac bc
  obtain ⟨R,⟨d⟩⟩ := h ⟨a,b,c,ab,ac,bc⟩
  exact d.equation

end Sic4.Anchor

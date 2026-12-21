import Sic4.TernaryCertData
import Sic4.TernaryModelData

/-! Interpretation of the packed residue chart. Dot products and the
normalizing divisions are checked against the four Walsh seeds. -/

namespace Sic4.Walsh.Cert
open Matrix
variable {F : Type} [Field F] [CharP F 3] {x i : F}

theorem eval_sum4 (x : F) (g : Fin 4 → ℕ) :
    eval x (sum4 g) = ∑ n, eval x (g n) := by
  simp only [sum4, eval_plus, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  exact add_assoc _ _ _

theorem eval_sum16 (x : F) (g : Site → ℕ) :
    eval x (sum16 g) = ∑ n, eval x (g n) := by
  simp only [sum16, eval_sum4, Fintype.sum_prod_type]

private theorem two_bit (x : F) : eval x 2 = -1 := by
  have two : (2 : F) = -1 := by linear_combination three_zero F
  norm_num [eval,d0,d1,d2,d3]
  exact two

private theorem i_bit (hx : x^2 = 2 + i) : eval x 10 = i := by
  norm_num [eval,d0,d1,d2,d3]
  linear_combination hx + three_zero F

private theorem neg_i_bit (hx : x^2 = 2 + i) : eval x 20 = -i := by
  norm_num [eval,d0,d1,d2,d3]
  linear_combination 2 * hx + (2+i) * three_zero F

theorem eval_phase (hi : i ^ 2 = -1) (hx : x^2 = 2 + i) (k u : Site) :
    eval x (phaseCode k u) = phaseChar i k u := by
  let n := k.1.val * u.1.val + k.2.val * u.2.val
  have four : i^4 = 1 := by rw [show 4 = 2 * 2 from rfl, pow_mul, hi]; ring
  have red : i ^ n = i ^ (n % 4) := by
    conv => lhs; rw [← Nat.mod_add_div n 4, pow_add, pow_mul, four, one_pow, mul_one]
  change eval x (![1,10,2,20] ⟨n % 4, Nat.mod_lt _ (by decide)⟩) = i ^ n
  rw [red]
  have aux (a : Fin 4) : eval x (![1,10,2,20] a) = i ^ a.val := by
    fin_cases a
    · exact (eval_one x).trans (pow_zero i).symm
    · exact (i_bit hx).trans (pow_one i).symm
    · exact (two_bit x).trans hi.symm
    · exact (neg_i_bit hx).trans (by change -i = i^3; rw [pow_succ,hi,neg_one_mul])
  exact aux ⟨n % 4, Nat.mod_lt _ (by decide)⟩

private def seedCode (b : ℕ) (u : Fin 4) : Fin 4 → ℕ :=
  ![![3,1,1,1], ![b,3,1,times 2 b],
    ![b,b,3,2], ![b,1,times 2 b,3]] u

private def signCode (a : Fin 2) := if a = 0 then 1 else 2

private def rayCode (b : ℕ) (u : Label) : Fin 4 → ℕ :=
  let v := seedCode b (decode u).1
  let a := signCode (decode u).2.1
  let c := signCode (decode u).2.2
  ![v 0, times a (v 1), times c (v 2), times (times a c) (v 3)]

private def dotCode (u t : Site) :=
  sum4 fun j => times (rayCode 20 (weylLabel u) j) (rayCode 10 (weylLabel t) j)

private theorem seed_eval (q : x ^ 4 = x ^ 2 + 1) (b : ℕ) (u j : Fin 4) :
    eval x (seedCode b u j) = modelSeed x (eval x b) u j := by
  have xbit : eval x 3 = x := by norm_num [eval,d0,d1,d2,d3]
  fin_cases u <;> fin_cases j <;>
    simp [seedCode, modelSeed, eval_one, xbit, eval_times q, two_bit]

private theorem ray_eval (q : x ^ 4 = x ^ 2 + 1) (b : ℕ) (u : Label) (j : Fin 4) :
    eval x (rayCode b u j) = modelRay x (eval x b) u j := by
  have sign (a : Fin 2) : eval x (signCode a) = modelSign F a := by
    simp only [signCode, modelSign, apply_ite (eval x), eval_one, two_bit]
  fin_cases j <;> simp [rayCode, modelRay, seed_eval q, eval_times q, sign]

private def rawEntry (x i : F) (u t : Site) :=
  modelRay x (-i) (weylLabel u) ⬝ᵥ modelRay x i (weylLabel t)

private theorem dot_eval (hi : i ^ 2 = -1) (hx : x^2 = 2 + i) (u t : Site) :
    eval x (dotCode u t) = rawEntry x i u t := by
  have q := quartic hi hx
  simp only [dotCode, eval_sum4, eval_times q, ray_eval q, i_bit hx, neg_i_bit hx,
    rawEntry, dotProduct]

private theorem chart_check :
    ∀ u t : Site, times (times (codeC u t) 9) (dotCode 0 t) =
      times (dotCode 0 u) (dotCode u t) := by
  decide +kernel

private theorem row_check :
    ∀ t : Site, times (dotCode 0 t) (dotCode t 0) = if t = 0 then 10 else 20 := by
  decide +kernel

theorem chart_eval (hi : i ^ 2 = -1) (hx : x^2 = 2 + i) (u t : Site) :
    eval x (codeC u t) = modelChart x i 0 (weylLabel u) (weylLabel t) := by
  have q := quartic hi hx
  have hn : i ≠ 0 := by
    intro h
    rw [h, zero_pow (by decide : 2 ≠ 0)] at hi
    exact neg_ne_zero.mpr one_ne_zero hi.symm
  have nx : x ≠ 0 := by
    intro h
    simp [h] at q
  have r := congrArg (eval x) (row_check t)
  rw [eval_times q, dot_eval hi hx, dot_eval hi hx, apply_ite (eval x), i_bit hx,
    neg_i_bit hx] at r
  have nr : rawEntry x i 0 t ≠ 0 := by
    intro e
    rw [e, zero_mul] at r
    split at r
    · exact hn r.symm
    · exact neg_ne_zero.mpr hn r.symm
  have hh := congrArg (eval x) (chart_check u t)
  have square : eval x 9 = x^2 := by norm_num [eval,d0,d1,d2,d3]
  simp only [eval_times q, dot_eval hi hx, square] at hh
  change eval x (codeC u t) =
    (rawEntry x i 0 u / (x^2 + 3)) * (rawEntry x i u t / (x^2 + 3)) /
      (rawEntry x i 0 t / (x^2 + 3))
  rw [three_zero F, add_zero]
  field_simp
  linear_combination hh

end Sic4.Walsh.Cert

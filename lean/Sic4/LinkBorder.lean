import Sic4.LinkSums
import Sic4.LinkCounts
import Sic4.LinkPairs
import Sic4.ThirdClassification

/-! A real polynomial on triangle phases and its values at a positive quartet. -/
noncomputable section
namespace Sic4.Link
open Finset

def cut (t : ℝ) : ℝ := t * (t - g) * (t^2 - g)

theorem cut_zero (t : ℝ) : cut t = 0 ↔ t = 0 ∨ t = g ∨ t^2 = g := by
  simp only [cut,mul_eq_zero,sub_eq_zero,or_assoc]

theorem cut_one : cut 1 ≠ 0 := by
  simp [cut_zero,g_lt_one.ne']

theorem transfer {S T : SIC} {σ : Equiv.Perm Label} (h : S.EquivalentVia T σ)
    (a b c : Label) : x S a b c = x T (σ a) (σ b) (σ c) := by
  have t := (S.equivalentVia_iff_triple T σ a).mp h b c
  unfold x phase Flow.g
  rw [show overlap (S.v a) (S.v b) * overlap (S.v b) (S.v c) *
    overlap (S.v c) (S.v a) = T.triple (σ a) (σ b) (σ c) from t]
  rfl

variable {S : SIC} (Q : Quartet S)

theorem internal (i j k : Fin 4) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    x S (Q.b i) (Q.b j) (Q.b k) = 1 := by
  have q : (Real.sqrt 5 : ℂ)^2 = 5 := Quartet.qsq
  have e : phase S (Q.b i) (Q.b j) (Q.b k) = 1 := by
    unfold phase Flow.g
    rw [Q.gram i j ij, Q.gram j k jk, Q.gram k i ik.symm]
    linear_combination ((Real.sqrt 5 : ℂ)^2+5)*q / 25
  rw [x,e,Complex.one_re]

theorem external (i j : Fin 4) (ij : i ≠ j) (k : Label) (hk : k ∈ Q.rest) :
    cut (x S (Q.b i) (Q.b j) k) = 0 := by
  have ratio : phase S (Q.b i) (Q.b j) k = Q.code k j * star (Q.code k i) := by
    have unit : Q.gauge k * star (Q.gauge k) = 1 := by
      rw [Complex.star_def,Complex.mul_conj,Q.gauge_unit,Complex.ofReal_one]
    have rev : star (overlap (S.v (Q.b i)) (S.v k)) = overlap (S.v k) (S.v (Q.b i)) :=
      Flow.reverse S (Q.b i) k
    unfold phase Flow.g
    rw [Q.gram i j ij,Q.code_apply,Q.code_apply,star_mul,star_mul,Quartet.qstar,rev]
    change 5 * Quartet.q * (Quartet.q/5 * _ * _) = _
    linear_combination -(Quartet.q^2 * overlap (S.v (Q.b j)) (S.v k) *
      overlap (S.v k) (S.v (Q.b i))) * unit
  rw [cut_zero,x,ratio]
  exact real_code Q k hk j i ij.symm

end Sic4.Link

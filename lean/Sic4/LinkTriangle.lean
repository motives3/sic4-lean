import Sic4.LinkSums
import Sic4.ThirdClassification

/-! A positive triangle fixes the product of the three incident phases. -/

noncomputable section
namespace Sic4.Link
open Sic4.Flow

variable (S : SIC)

theorem phase_one (a b c : Label) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (h : x S a b c = 1) : phase S a b c = 1 := by
  have n := phase_normSq S a b c ab ac bc
  unfold x at h
  rw [Complex.normSq_apply, h, one_mul, add_eq_left, mul_self_eq_zero] at n
  exact Complex.ext h n

private theorem root_sq : (Real.sqrt 5 : ℂ)^2 = 5 := by
  exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)

theorem fan_identity (a b c k : Label) (ak : a ≠ k) (bk : b ≠ k) (ck : c ≠ k) :
    phase S a b k * phase S b c k * phase S c a k = phase S a b c := by
  have edge (i : Label) (ik : i ≠ k) : g S i k * g S k i = 1/5 := by
    rw [digon,if_neg ik,mul_zero,add_zero]
  calc
    _ = phase S a b c * (5 * (Real.sqrt 5 : ℂ))^2 *
        (g S a k * g S k a) * (g S b k * g S k b) * (g S c k * g S k c) := by
      unfold phase
      ring
    _ = _ := by
      rw [edge a ak,edge b bk,edge c ck,mul_pow,root_sq]
      ring

theorem fan_prod (a b c k : Label) (ak : a ≠ k) (bk : b ≠ k) (ck : c ≠ k)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) (h : x S a b c = 1) :
    phase S a b k * phase S b c k * phase S c a k = 1 :=
  (fan_identity S a b c k ak bk ck).trans (phase_one S a b c ab ac bc h)

private theorem edge_reverse {T : SIC} {i j : Label}
    (h : g T i j = (Real.sqrt 5 : ℂ)/5) : g T j i = (Real.sqrt 5 : ℂ)/5 := by
  rw [← Flow.reverse, h]
  simp [Complex.star_def]

private theorem inner_edge (a i j : Label) (ai : a ≠ i) (aj : a ≠ j) (ij : i ≠ j)
    (h : x S a i j = 1) : g (S.dephaseAt a) i j = (Real.sqrt 5 : ℂ)/5 := by
  have eq := (S.equivalentVia_iff_triple (S.dephaseAt a) 1 a).mp
    (S.dephase_equivalent a) i j
  have v := phase_one S a i j ai aj ij h
  change (5 * (Real.sqrt 5 : ℂ)) * S.triple a i j = 1 at v
  rw [eq] at v
  have e : g (S.dephaseAt a) a i = (Real.sqrt 5 : ℂ)/5 := S.dephase_row a i ai.symm
  have f : g (S.dephaseAt a) a j = (Real.sqrt 5 : ℂ)/5 := S.dephase_row a j aj.symm
  change 5 * (Real.sqrt 5 : ℂ) * (g (S.dephaseAt a) a i * g (S.dephaseAt a) i j *
    g (S.dephaseAt a) j a) = 1 at v
  rw [e,edge_reverse f] at v
  calc
    _ = ((Real.sqrt 5 : ℂ)^2)^2 / 25 * g (S.dephaseAt a) i j := by rw [root_sq]; ring
    _ = _ := by linear_combination (Real.sqrt 5 : ℂ)/5 * v

/-- Only the three faces through a are needed after dephasing at a.
The four hypotheses allow the symmetric fan formulation. -/
theorem standard_fan (a b c k : Label) (ak : a ≠ k) (bk : b ≠ k) (ck : c ≠ k)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) (h : x S a b c = 1)
    (u : x S a b k = 1) (v : x S b c k = 1) (w : x S c a k = 1) :
    S.IsStandard := by
  have _ : phase S b c k = 1 := phase_one S b c k bc bk ck v
  have eab : g (S.dephaseAt a) a b = (Real.sqrt 5 : ℂ)/5 := S.dephase_row a b ab.symm
  have eac : g (S.dephaseAt a) a c = (Real.sqrt 5 : ℂ)/5 := S.dephase_row a c ac.symm
  have eak : g (S.dephaseAt a) a k = (Real.sqrt 5 : ℂ)/5 := S.dephase_row a k ak.symm
  have ebc := inner_edge S a b c ab ac bc h
  have ebk := inner_edge S a b k ab ak bk u
  have eck := inner_edge S a c k ac ak ck ((x_swap_left S a c k).trans w)
  have pos : (S.dephaseAt a).PositiveQuartet := by
    refine ⟨![a,b,c,k], ?_, ?_⟩
    · intro i j
      fin_cases i <;> fin_cases j <;>
        simp [ab, ac, ak, bc, bk, ck, ab.symm, ac.symm, ak.symm, bc.symm, bk.symm, ck.symm]
    · intro i j ne
      fin_cases i <;> fin_cases j
      · exact (ne rfl).elim
      · exact eab
      · exact eac
      · exact eak
      · exact edge_reverse eab
      · exact (ne rfl).elim
      · exact ebc
      · exact ebk
      · exact edge_reverse eac
      · exact edge_reverse ebc
      · exact (ne rfl).elim
      · exact eck
      · exact edge_reverse eak
      · exact edge_reverse ebk
      · exact edge_reverse eck
      · exact (ne rfl).elim
  obtain ⟨σ,eq⟩ := pos.standard
  exact ⟨_,(S.dephase_equivalent a).trans eq⟩

end Sic4.Link

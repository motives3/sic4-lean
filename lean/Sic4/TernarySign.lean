import Sic4.TernaryRecognition

/-! A sign detected by the two-step path values on the residue orbit. -/
noncomputable section
namespace Sic4.Walsh
open Cert IsLocalRing SIC Matrix FourierTail

variable {F : Type} [Field F] [CharP F 3] {t j : F}

private def fourthCode (a : ℕ) := times (times a a) (times a a)
private def eightiethCode (a : ℕ) :=
  let b := fourthCode (fourthCode a)
  times b (fourthCode b)

private theorem exclusion :
    ∀ u v : Site, eightiethCode (plus (codeC u v) 20) = 1 := by
  decide +kernel

private theorem code_twenty (h : t^2 = 2+j) : eval t 20 = -j := by
  norm_num [eval,d0,d1,d2,d3]
  linear_combination 2 * h + (2+j) * three_zero F

private theorem zero_test (q : t^4 = t^2+1) (n : ℕ) (e : eightiethCode n = 1) :
    eval t n ≠ 0 := by
  intro hz
  have r := congrArg (eval t) e
  simp only [eightiethCode,fourthCode,eval_times q,hz,zero_mul,eval_one] at r
  exact zero_ne_one r

def PathSign (A : Matrix Label Label F) (s : F) : Prop :=
  (∃ x z y, pathRatio A x z y = -s) ∧ (∀ x z y, pathRatio A x z y ≠ s)

private theorem positive_chart (hj : j^2 = -1) (ht : t^2 = 2+j)
    (g : Grid (modelGram t j)) : PathSign (modelGram t j) j := by
  constructor
  · refine ⟨0,weylLabel (2,0),weylLabel (0,2),?_⟩
    change modelChart t j 0 _ _ = _
    rw [← chart_eval hj ht]
    exact code_twenty ht
  · intro x z y
    obtain ⟨a,rfl⟩ := weylLabel_bijective.surjective x
    obtain ⟨b,rfl⟩ := weylLabel_bijective.surjective z
    obtain ⟨c,rfl⟩ := weylLabel_bijective.surjective y
    have r := g a (b-a) (c-a)
    rw [add_sub_cancel,add_sub_cancel] at r
    rw [r]
    change modelChart t j 0 _ _ ≠ _
    rw [← chart_eval hj ht]
    intro he
    apply zero_test (quartic hj ht) _ (exclusion (b-a) (c-a))
    rw [eval_plus,he,code_twenty ht,add_neg_cancel]

theorem model_sign (hj : j^2 = -1) (ht : (t^2-2)^2 = -1)
    (g : Grid (modelGram t j)) : PathSign (modelGram t j) (t^2-2) := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (ht.trans hj.symm) with eq|eq
  · rw [eq]
    exact positive_chart hj (by linear_combination eq) g
  · rw [eq]
    have tr : modelGram t (-j) = (modelGram t j)ᵀ := Matrix.ext (modelGram_neg t j)
    have h := positive_chart (by rw [neg_sq,hj] : (-j)^2 = -1)
      (by linear_combination eq : t^2 = 2+(-j)) (tr.symm ▸ g.transpose)
    rw [tr] at h
    obtain ⟨⟨a,b,c,hc⟩,hne⟩ := h
    exact ⟨⟨c,b,a,by rwa [pathRatio_transpose] at hc⟩,fun x z y =>
      by simpa only [pathRatio_transpose] using hne y z x⟩

end Sic4.Walsh

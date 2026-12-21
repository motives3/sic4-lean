import Sic4.LinkWalsh

/-! A weighted integer norm on the Walsh order. The chosen weights are
1,3,3,9 on each half. The reduction rules cost at most 5 for squaring
the second and third basis elements, which fits the weight 3 squared. -/
namespace Sic4.Anchor.Weight
open Link.WalshCheck

def wQ (z : Q) : ℤ := |z.1| + 3 * |z.2|
def wR (z : R) : ℤ := wQ z.1 + 3 * wQ z.2
def wC (z : C) : ℤ := wR z.1 + wR z.2

@[simp] theorem zeroQ : wQ 0 = 0 := by simp [wQ]
@[simp] theorem zeroR : wR 0 = 0 := by simp [wR]
@[simp] theorem zeroC : wC 0 = 0 := by simp [wC]

theorem nonnegQ (z : Q) : 0 ≤ wQ z := by unfold wQ; positivity
theorem nonnegR (z : R) : 0 ≤ wR z := by unfold wR wQ; positivity
theorem nonnegC (z : C) : 0 ≤ wC z := add_nonneg (nonnegR _) (nonnegR _)

theorem addQ_le (x y : Q) : wQ (x+y) ≤ wQ x + wQ y := by
  simp only [wQ,Prod.fst_add,Prod.snd_add]
  linarith only [abs_add_le x.1 y.1,abs_add_le x.2 y.2]

theorem addR_le (x y : R) : wR (x+y) ≤ wR x + wR y := by
  simp only [wR,Prod.fst_add,Prod.snd_add]
  linarith only [addQ_le x.1 y.1,addQ_le x.2 y.2]

theorem addC_le (x y : C) : wC (x+y) ≤ wC x + wC y := by
  simp only [wC,Prod.fst_add,Prod.snd_add]
  linarith only [addR_le x.1 y.1,addR_le x.2 y.2]

@[simp] theorem negQ (x : Q) : wQ (-x) = wQ x := by simp [wQ]
@[simp] theorem negR (x : R) : wR (-x) = wR x := by simp [wR]
@[simp] theorem negC (x : C) : wC (-x) = wC x := by simp [wC]

theorem subR_le (x y : R) : wR (x-y) ≤ wR x + wR y := by
  rw [sub_eq_add_neg]
  exact (addR_le _ _).trans_eq (by rw [negR])

theorem mulQ_le (x y : Q) : wQ (mulQ x y) ≤ wQ x * wQ y := by
  unfold mulQ wQ
  dsimp only
  refine (add_le_add (abs_add_le _ _) (mul_le_mul_of_nonneg_left (abs_add_le _ _)
    (by norm_num : (0 : ℤ) ≤ 3))).trans ?_
  simp only [abs_mul, show |(5 : ℤ)| = 5 by decide]
  linarith only [mul_nonneg (abs_nonneg x.2) (abs_nonneg y.2)]

theorem mulR_le (x y : R) : wR (mulR x y) ≤ wR x * wR y := by
  unfold mulR wR
  dsimp only
  refine (add_le_add (addQ_le _ _) (mul_le_mul_of_nonneg_left (addQ_le _ _)
    (by norm_num : (0 : ℤ) ≤ 3))).trans ?_
  have h := mulQ_le (2,1) (mulQ x.2 y.2)
  rw [show wQ (2,1) = 5 by decide] at h
  linarith only [h, mulQ_le x.1 y.1,mulQ_le x.1 y.2,mulQ_le x.2 y.1,mulQ_le x.2 y.2,
    mul_nonneg (nonnegQ x.2) (nonnegQ y.2)]

theorem mulC_le (x y : C) : wC (mulC x y) ≤ wC x * wC y := by
  unfold mulC wC
  dsimp only
  refine (add_le_add (subR_le _ _) (addR_le _ _)).trans ?_
  linarith only [mulR_le x.1 y.1,mulR_le x.1 y.2,mulR_le x.2 y.1,mulR_le x.2 y.2]

theorem coeffR (z : R) : |z.1.1| ≤ wR z ∧ |z.1.2| ≤ wR z ∧
    |z.2.1| ≤ wR z ∧ |z.2.2| ≤ wR z := by
  unfold wR wQ
  have a := abs_nonneg z.1.1
  have b := abs_nonneg z.1.2
  have c := abs_nonneg z.2.1
  have d := abs_nonneg z.2.2
  omega

theorem fst_le (z : C) : wR z.1 ≤ wC z := le_add_of_nonneg_right (nonnegR _)
theorem snd_le (z : C) : wR z.2 ≤ wC z := le_add_of_nonneg_left (nonnegR _)

theorem coeffC (z : C) : |z.1.1.1| ≤ wC z ∧ |z.1.1.2| ≤ wC z ∧
    |z.1.2.1| ≤ wC z ∧ |z.1.2.2| ≤ wC z ∧ |z.2.1.1| ≤ wC z ∧
    |z.2.1.2| ≤ wC z ∧ |z.2.2.1| ≤ wC z ∧ |z.2.2.2| ≤ wC z := by
  obtain ⟨a,b,c,d⟩ := coeffR z.1
  obtain ⟨e,f,g,h⟩ := coeffR z.2
  exact ⟨a.trans (fst_le _),b.trans (fst_le _),c.trans (fst_le _),d.trans (fst_le _),
    e.trans (snd_le _),f.trans (snd_le _),g.trans (snd_le _),h.trans (snd_le _)⟩

end Sic4.Anchor.Weight

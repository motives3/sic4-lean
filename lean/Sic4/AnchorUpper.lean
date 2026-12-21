import Sic4.AnchorCorrectionRank
import Sic4.LinkWalsh

/-! Rank upper bounds from real relations among the rows of a complex
matrix. The four short blocks use integral coefficients in ℤ[√5]. -/
noncomputable section
namespace Sic4.Anchor.Correction
open Finset Matrix Link.WalshCheck

set_option maxHeartbeats 1500000
set_option maxRecDepth 3500

/-- Each column of H is a real relation among all the rows of V.
A diagonal minor proves independence of the relations. -/
theorem rank_of_relations {I J L : Type*} [Fintype I] [Fintype J] [Fintype L]
    (V : Matrix I L ℂ) (H : Matrix I J ℝ) (p : J → I)
    (diag : ∀ j, H (p j) j ≠ 0) (off : ∀ j k, j ≠ k → H (p j) k = 0)
    (kill : ∀ j l, ∑ i, V i l * (H i j : ℂ) = 0) :
    (parts V).rank + Fintype.card J ≤ Fintype.card I := by
  classical
  have inj : Function.Injective H.mulVecLin := by
    intro x y he
    funext j
    have read (z : J → ℝ) : H.mulVecLin z (p j) = H (p j) j * z j := by
      rw [mulVecLin_apply, mulVec, dotProduct, sum_eq_single j]
      · intro k _ h
        rw [off j k h.symm, zero_mul]
      · exact fun h => (h (mem_univ _)).elim
    exact mul_left_cancel₀ (diag j) ((read x).symm.trans ((congrFun he _).trans (read y)))
  have null : parts V * H = 0 := by
    refine Matrix.ext fun i j => ?_
    cases i with
    | inl l =>
      simpa only [mul_apply, parts, Matrix.of_apply, Sum.elim_inl, Matrix.zero_apply,
        Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
        sub_zero, Complex.zero_re] using congrArg Complex.re (kill j l)
    | inr l =>
      simpa only [mul_apply, parts, Matrix.of_apply, Sum.elim_inr, Matrix.zero_apply,
        Complex.im_sum, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
        zero_add, Complex.zero_im] using congrArg Complex.im (kill j l)
  have inc : LinearMap.range H.mulVecLin ≤ LinearMap.ker (parts V).mulVecLin := by
    rintro _ ⟨x,rfl⟩
    rw [LinearMap.mem_ker, mulVecLin_apply, mulVecLin_apply, mulVec_mulVec, null, zero_mulVec]
  have h := Submodule.finrank_mono inc
  rw [LinearMap.finrank_range_of_inj inj,Module.finrank_pi] at h
  have e := (parts V).mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_pi] at e
  exact (Nat.add_le_add_left h _).trans_eq e

/-- A row of 70 integral coefficients of the Walsh order. Each of the
eight components has 40 bits and a common bias of 2^39. -/
def decodeRow (x : ℕ) (j : Fin 70) : C :=
  let v := x >>> (320*j.val)
  let d := fun k : ℕ => (((v >>> (40*k)) % 1099511627776 : ℕ) : ℤ) - 549755813888
  (((d 0,d 1),(d 2,d 3)),((d 4,d 5),(d 6,d 7)))

def scaleQ (x : C) (a : Q) : C :=
  if a = 0 then 0 else
    ((mulQ x.1.1 a, mulQ x.1.2 a), (mulQ x.2.1 a, mulQ x.2.2 a))

private theorem scaleQ_eval (x : C) (a : Q) :
    evalC (scaleQ x a) = evalC x * (evalQ a : ℂ) := by
  unfold scaleQ
  split
  · rename_i h
    subst a
    apply Complex.ext <;> simp [evalC,evalR,evalQ]
  apply Complex.ext <;> simp [evalC,evalR,valQ_mul] <;> ring

def relation {n : ℕ} (X : Matrix (Fin n) (Fin 70) C) (w : Fin n → Q) (l : Fin 70) : C :=
  (List.ofFn fun i => scaleQ (X i l) (w i)).sum

private theorem sum_val (z : List C) : evalC z.sum = (z.map evalC).sum := by
  induction z with
  | nil => apply Complex.ext <;> simp [evalC,evalR,evalQ]
  | cons a t ih => rw [List.sum_cons, valC_add, ih, List.map_cons, List.sum_cons]

/-- Row relations on a scaled integral table imply the required real rank
bound. No assumption of exact rank or exact pivot status on the remaining
rows enters this argument. -/
theorem rank_of_integral {n k : ℕ} (V : Matrix (Fin n) (Fin 70) ℂ)
    (X : Matrix (Fin n) (Fin 70) C)
    (entries : ∀ i j, evalC (X i j) = 4^11 * V i j)
    (w : Fin k → Fin n → Q) (p : Fin k → Fin n)
    (diag : ∀ j, (w j (p j)).1 ≠ 0 ∧ (w j (p j)).2 = 0)
    (off : ∀ j h, j ≠ h → w h (p j) = 0)
    (kill : ∀ j l, relation X (w j) l = 0) :
    (parts V).rank + k ≤ n := by
  let H : Matrix (Fin n) (Fin k) ℝ := Matrix.of fun i j => evalQ (w j i)
  have nz (j : Fin k) : H (p j) j ≠ 0 := by
    simp [H, evalQ, (diag j).1, (diag j).2]
  have z (j h : Fin k) (jh : j ≠ h) : H (p j) h = 0 := by
    simp [H, off j h jh, evalQ]
  have e (j : Fin k) (l : Fin 70) : ∑ i, V i l * (H i j : ℂ) = 0 := by
    have eq := congrArg evalC (kill j l)
    rw [relation, sum_val, List.map_ofFn, List.sum_ofFn,
      show evalC 0 = 0 by apply Complex.ext <;> simp [evalC,evalR,evalQ]] at eq
    simp only [Function.comp_apply,scaleQ_eval,entries,mul_assoc,← Finset.mul_sum] at eq
    exact (mul_eq_zero.mp eq).resolve_left (by norm_num)
  simpa only [Fintype.card_fin] using rank_of_relations V H p nz z e

end Sic4.Anchor.Correction

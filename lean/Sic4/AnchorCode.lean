import Sic4.AnchorModulus
import Sic4.AnchorWeightBound
import Sic4.AnchorDigits

/-! Evaluate in one large residue ring, keeping an a priori coefficient
bound on the algebraic integer represented by the result. -/
namespace Sic4.Anchor.Wide
open Link.WalshCheck Weight Finset
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

def Code (z : ℂ) (v : ℕ) (b : ℤ) : Prop :=
  ∃ x : C, evalC x = z ∧ red x = (v : Z) ∧ wC x ≤ b

variable {x y : ℂ} {a b : ℕ} {r s : ℤ}

theorem Code.weaken (h : Code x a r) (le : r ≤ s) : Code x a s := by
  obtain ⟨z,hz,hv,hr⟩ := h
  exact ⟨z,hz,hv,hr.trans le⟩

theorem Code.zero : Code 0 0 0 := by
  refine ⟨intC 0,?_,?_,?_⟩
  · apply Complex.ext <;> simp [evalC,evalR,evalQ,intC]
  · simp [redInt]
  · decide +kernel

theorem Code.one : Code 1 1 1 := by
  refine ⟨intC 1,?_,?_,?_⟩
  · apply Complex.ext <;> simp [evalC,evalR,evalQ,intC]
  · simp [redInt]
  · decide +kernel

theorem Code.four : Code 4 4 128 := by
  refine ⟨intC 4,?_,?_,?_⟩
  · apply Complex.ext <;> norm_num [evalC,evalR,evalQ,intC]
  · simp [redInt]
  · decide +kernel

theorem Code.add (h : Code x a r) (k : Code y b s) : Code (x+y) (a+b) (r+s) := by
  obtain ⟨w,hx,ha,hr⟩ := h
  obtain ⟨v,hy,hb,hs⟩ := k
  exact ⟨w+v, by rw [valC_add,hx,hy], by rw [red_add,ha,hb,Nat.cast_add],
    (addC_le _ _).trans (add_le_add hr hs)⟩

theorem Code.mul (h : Code x a r) (k : Code y b s) : Code (x*y) (a*b) (r*s) := by
  obtain ⟨w,hx,ha,hr⟩ := h
  obtain ⟨v,hy,hb,hs⟩ := k
  exact ⟨mulC w v, by rw [valC_mul,hx,hy], by rw [red_mul,ha,hb,Nat.cast_mul],
    (mulC_le _ _).trans (mul_le_mul hr hs (nonnegC _) ((nonnegC _).trans hr))⟩

theorem Code.cut (h : Code x a r) : Code x (a % modulus) r := by
  obtain ⟨w,hx,ha,hr⟩ := h
  exact ⟨w,hx,by rw [ZMod.natCast_mod,ha],hr⟩

theorem Code.pow (h : Code x a r) (n : ℕ) : Code (x^n) (a^n) (r^n) := by
  induction n with
  | zero => rw [pow_zero,pow_zero,pow_zero]; exact one
  | succ n ih => rw [pow_succ,pow_succ,pow_succ]; exact ih.mul h

theorem Code.sum {f : Label → ℂ} {g : Label → ℕ} (h : ∀ i, Code (f i) (g i) r) :
    Code (∑ i, f i) (Finite.total g) (16*r) := by
  have sm (s : Finset Label) :
      Code (∑ i ∈ s, f i) (∑ i ∈ s, g i) ((s.card : ℤ) * r) := by
    induction s using Finset.induction_on with
    | empty => simp only [sum_empty,card_empty,Nat.cast_zero,zero_mul]; exact zero
    | @insert a s ha ih =>
      rw [sum_insert ha,sum_insert ha,card_insert_of_notMem ha,Nat.cast_add,Nat.cast_one,
        add_mul,one_mul,add_comm _ r]
      exact (h a).add ih
  have e : Finite.total g = ∑ i, g i := by
    simp only [Finite.total,Fin.sum_univ_succ,Fin.sum_univ_zero,add_assoc,add_zero]
    rfl
  rw [e]
  simpa only [card_univ,Label,Fintype.card_fin,Nat.cast_ofNat] using sm univ

end Sic4.Anchor.Wide

import Sic4.SixKernel
import Sic4.SixResidual
import Sic4.SixCubic

/-! Testing a cubic on two lists after cancellation of their common rays. -/
noncomputable section
namespace Sic4.Six
open Matrix Finset
open scoped Matrix

def roots (A : Forms) (S T : SIC) : Prop :=
  ∀ i ∈ (S.common T)ᶜ, root A (S.v i)

def total (A : Forms) (S T : SIC) (a b c z : Vec) : ℂ :=
  ∑ i ∈ (S.common T)ᶜ, term A a b c z (S.v i)

def delta (A : Forms) (S T : SIC) (a b c z : Vec) : ℂ :=
  total A S T a b c z - total A T S a b c z

theorem delta_first (A : Forms) (S T : SIC) (hs : roots A S T) (ht : roots A T S)
    (a b c z : Vec) : delta A S T a b c z = delta A S T b a c z := by
  have swap (U V : SIC) (h : roots A U V) : total A U V a b c z = total A U V b a c z :=
    sum_congr rfl fun i hi => term_symm A a b c z (U.v i) (h i hi)
  unfold delta
  rw [swap S T hs, swap T S ht]

theorem delta_last (A : Forms) (S T : SIC)
    (a b c z : Vec) : delta A S T a b c z = delta A S T a c b z := by
  have swap (U V : SIC) : total A U V a b c z = total A U V a c b z := by
    refine sum_congr rfl fun i _ => ?_
    unfold term
    rw [mul_comm (b ⬝ᵥ U.v i)]
  unfold delta
  rw [swap S T, swap T S]

theorem delta_value (A : Forms) (S T : SIC) (hs : roots A S T) (ht : roots A T S)
    (i : Label) (hi : root A (S.v i)) (a : Vec) (ai : a ⬝ᵥ S.v i = 1) :
    delta A S T a a a (S.v i) = if i ∈ S.common T then 0 else jac A (S.v i) := by
  have off : total A T S a a a (S.v i) = 0 := by
    refine sum_eq_zero fun j hj => term_off A a (S.v i) (T.v j) hi (ht j hj)
      (T.unit j) (S.unit i) (fun h => mem_compl.mp hj ((T.mem_common S j).mpr ⟨i,h⟩))
  rw [delta, off, sub_zero, total]
  have zero (j : Label) (hj : j ∈ (S.common T)ᶜ) (ne : j ≠ i) :
      term A a a a (S.v i) (S.v j) = 0 :=
    term_off A a (S.v i) (S.v j) hi (hs j hj) (S.unit j) (S.unit i)
      (fun eq => ne (S.independent.injective eq))
  split
  · rename_i h
    exact sum_eq_zero fun j hj => zero j hj (by rintro rfl; exact mem_compl.mp hj h)
  · rename_i h
    rw [sum_eq_single_of_mem i (mem_compl.mpr h) zero, term_diag A a _ hi (S.unit i) ai]

def measure (S : SIC) (t : I → Label) : Forms := fun i =>
  (5 : ℂ) • S.P (t i) - 1

def away (t : I → Label) (i : Label) : Prop := ∀ j, j ≠ r → j ≠ s → i ≠ t j

def shared (S T : SIC) (t : I → Label) : Prop :=
  ∀ j, j ≠ r → j ≠ s → t j ∈ S.common T

theorem is_root (S : SIC) (t : I → Label) (i : Label) (h : away t i) :
    root (measure S t) (S.v i) := by
  intro j jr js
  have e := S.tr_pair (t j) i
  rw [if_neg (h j jr js).symm] at e
  have q : ((measure S t j) * S.P i).trace = 0 := by
    rw [measure,sub_mul,one_mul,smul_mul_assoc,trace_sub,trace_smul,smul_eq_mul,e,S.tr_P]
    norm_num
  rw [SIC.P,mul_vecMulVec,trace_vecMulVec,dotProduct_comm] at q
  exact q

theorem both_roots (S T : SIC) (t : I → Label) (h : shared S T t) :
    roots (measure S t) S T ∧ roots (measure S t) T S := by
  constructor
  · intro i hi
    apply is_root
    intro j jr js eq
    exact mem_compl.mp hi (eq.symm ▸ h j jr js)
  · intro i hi j jr js
    obtain ⟨k, hk⟩ := (S.mem_common T _).mp (h j jr js)
    have ne : k ≠ i := by
      rintro rfl
      exact mem_compl.mp hi ((T.mem_common S _).mpr ⟨t j,hk.symm⟩)
    have e := T.tr_pair k i
    rw [if_neg ne] at e
    have q : ((measure S t j) * T.P i).trace = 0 := by
      rw [measure,hk,sub_mul,one_mul,smul_mul_assoc,trace_sub,trace_smul,smul_eq_mul,e,T.tr_P]
      norm_num
    rw [SIC.P,mul_vecMulVec,trace_vecMulVec,dotProduct_comm] at q
    exact q

end Sic4.Six

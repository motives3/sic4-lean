import Sic4.SixDelta
import Sic4.SixVariation
import Sic4.SixSecond

/-! All disputed rays have the same bordered determinant.
An additional common root forces that value to be zero. -/
noncomputable section
namespace Sic4.Six
open Matrix Finset
open scoped Matrix

theorem delta_scale (A : Forms) (S T : SIC) (a b c d z : Vec) :
    (a ⬝ᵥ z) * delta A S T b c d z = (b ⬝ᵥ z) * delta A S T a c d z := by
  have one (U V : SIC) :
      (a ⬝ᵥ z) * total A U V b c d z - (b ⬝ᵥ z) * total A U V a c d z =
      ∑ i ∈ (U.common V)ᶜ, (c ⬝ᵥ U.v i) * (d ⬝ᵥ U.v i) *
        pair (block A (U.v i) z) r s (left a) (left b) := by
    rw [total, total, mul_sum, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    unfold term
    rw [← border_cross A a b _ z (U.unit i)]
    ring
  have eq := mixed_second A S T a b c d z
  rw [← one S T, ← one T S] at eq
  unfold delta
  linear_combination eq

theorem delta_cubic (A : Forms) (S T : SIC) (a b c z w : Vec) :
    ∃ p q : ℂ, ∀ t : ℂ, delta A S T a b c (z + t • w) =
      delta A S T a b c z + t*p + t^2*q + t^3*delta A S T a b c w := by
  have variation (U V : SIC) : ∃ p q : ℂ, ∀ t : ℂ, total A U V a b c (z + t • w) =
      total A U V a b c z + t*p + t^2*q + t^3*total A U V a b c w := by
    choose p q law using fun i => term_cubic A a b c z w (U.v i)
    refine ⟨∑ i ∈ (U.common V)ᶜ, p i, ∑ i ∈ (U.common V)ᶜ, q i, fun t => ?_⟩
    simp only [total,law,sum_add_distrib,Finset.mul_sum]
  obtain ⟨p,q,f⟩ := variation S T
  obtain ⟨u,v,g⟩ := variation T S
  refine ⟨p-u,q-v,fun t => ?_⟩
  unfold delta
  rw [f,g]
  ring

/-- On the first list, give an extra common root value zero and a
disputed root its own determinant. These values must coincide. -/
theorem equal_on_roots (A : Forms) (S T : SIC) (hs : roots A S T) (ht : roots A T S)
    (i j : Label) (hi : root A (S.v i)) (hj : root A (S.v j)) :
    (if i ∈ S.common T then 0 else jac A (S.v i)) =
    (if j ∈ S.common T then 0 else jac A (S.v j)) := by
  by_cases ij : i = j
  · rw [ij]
  obtain ⟨a,b,ai,aj,bi,bj⟩ := S.dual_pair i j ij
  rw [← delta_value A S T hs ht i hi a ai, ← delta_value A S T hs ht j hj b bj]
  exact cubic_compare _ (delta_scale A S T) (delta_first A S T hs ht) (delta_last A S T)
    (delta_cubic A S T) a b _ _ ai aj bi bj

/-- The six active rows are indexed by the two copies of 1,2,3.
Repeated anchors are permitted. -/
theorem common_jacobian (S T : SIC) (t : I → Label) (h : shared S T t)
    (i j : Label) (hi : away t i) (hj : away t j) :
    (if i ∈ S.common T then 0 else jac (measure S t) (S.v i)) =
    (if j ∈ S.common T then 0 else jac (measure S t) (S.v j)) :=
  equal_on_roots _ S T (both_roots S T t h).1 (both_roots S T t h).2 i j
    (is_root S t i hi) (is_root S t j hj)

/-- Two unequal determinants force every nonzero one into the common set. -/
theorem force_common (S T : SIC) (t : I → Label) (h : shared S T t)
    (i j : Label) (hi : away t i) (hj : away t j)
    (ne : jac (measure S t) (S.v i) ≠ jac (measure S t) (S.v j))
    (k : Label) (nz : jac (measure S t) (S.v k) ≠ 0) : k ∈ S.common T := by
  by_contra miss
  have hk : away t k := by
    intro l lr ls eq
    exact miss (eq.symm ▸ h l lr ls)
  have f (m : Label) (hm : away t m) :
      jac (measure S t) (S.v k) = jac (measure S t) (S.v m) := by
    have e := common_jacobian S T t h k m hk hm
    rw [if_neg miss] at e
    split at e
    · exact (nz e).elim
    · exact e
  exact ne ((f i hi).symm.trans (f j hj))

end Sic4.Six

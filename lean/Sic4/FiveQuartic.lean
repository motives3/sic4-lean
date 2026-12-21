import Sic4.FivePencil
import Sic4.FiveLinear

/-! A quartic built from the six-row cubic differences. -/
noncomputable section
namespace Sic4.Five
open Sic4.Six Matrix Finset
open scoped Matrix

def weighted (A : Forms) (N : Pencil) (S T : SIC) (a c z : Vec) : ℂ :=
  ∑ j, delta (insertM A (N j)) S T a (coord j) c z

def quart (A : Forms) (N : Pencil) (S T : SIC) (a b c z : Vec) : ℂ :=
  (a ⬝ᵥ z) * weighted A N S T b c z

theorem weighted_sums (A : Forms) (N : Pencil) (S T : SIC) (a c z : Vec) :
    weighted A N S T a c z =
      (∑ i ∈ (S.common T)ᶜ, (c ⬝ᵥ S.v i) * border (insertM A (atVec N (S.v i))) (S.v i) z a)
       - ∑ i ∈ (T.common S)ᶜ, (c ⬝ᵥ T.v i) * border (insertM A (atVec N (T.v i))) (T.v i) z a := by
  have one (U V : SIC) :
      ∑ j, total (insertM A (N j)) U V a (coord j) c z =
      ∑ i ∈ (U.common V)ᶜ, (c ⬝ᵥ U.v i) * border (insertM A (atVec N (U.v i))) (U.v i) z a := by
    unfold total
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [border_sum, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [term,coord_dot]
    ring
  simp only [weighted,delta,sum_sub_distrib,one]

theorem weighted_comm (A : Forms) (N : Pencil) (S T : SIC) (hs : fits A N S T) (ht : fits A N T S)
    (a c z : Vec) : weighted A N S T a c z = weighted A N S T c a z := by
  rw [weighted_sums,weighted_sums]
  congr 1
  · exact sum_congr rfl fun i hi => border_scale _ _ _ _ _
      (root_insert A N _ (hs i hi).1 (hs i hi).2)
  · exact sum_congr rfl fun i hi => border_scale _ _ _ _ _
      (root_insert A N _ (ht i hi).1 (ht i hi).2)

theorem quart_first (A : Forms) (N : Pencil) (S T : SIC) (a b c z : Vec) :
    quart A N S T a b c z = quart A N S T b a c z := by
  unfold quart weighted
  rw [mul_sum,mul_sum]
  exact sum_congr rfl fun _ _ => delta_scale _ _ _ _ _ _ _ _

theorem variation (A : Forms) (N : Pencil) (S T : SIC) (a b c z w : Vec) :
    ∃ p q r : ℂ, ∀ t : ℂ, quart A N S T a b c (z + t • w) = quart A N S T a b c z +
      t*p + t^2*q + t^3*r + t^4*quart A N S T a b c w := by
  choose p q law using fun j => delta_cubic (insertM A (N j)) S T b (coord j) c z w
  have e (t : ℂ) : weighted A N S T b c (z + t • w) =
      weighted A N S T b c z + t*(∑ j, p j) + t^2*(∑ j, q j) + t^3*weighted A N S T b c w := by
    simp only [weighted,law,sum_add_distrib,Finset.mul_sum]
  refine ⟨(a ⬝ᵥ z) * (∑ j, p j) + (a ⬝ᵥ w) * weighted A N S T b c z,
    (a ⬝ᵥ z) * (∑ j, q j) + (a ⬝ᵥ w) * (∑ j, p j),
    (a ⬝ᵥ z) * weighted A N S T b c w + (a ⬝ᵥ w) * (∑ j, q j), fun t => ?_⟩
  unfold quart
  rw [e,dotProduct_add,dotProduct_smul,smul_eq_mul]
  ring

theorem factor (A : Forms) (N : Pencil) (S T : SIC) (hs : fits A N S T) (ht : fits A N T S) :
    ∃ L : Vec →ₗ[ℂ] ℂ, ∀ a z : Vec, a ⬝ᵥ z = 1 → quart A N S T a a a z = L z := by
  apply linear_factor _ _ (quart_first A N S T) _ (variation A N S T)
  · intro a b c d z
    unfold quart
    rw [mul_left_comm]
  · intro a b c z
    rw [quart,quart,weighted_comm A N S T hs ht b c]

end Sic4.Five

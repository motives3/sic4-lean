import Sic4.AnchorCover
import Sic4.AnchorBody
import Sic4.AnchorBalance

/-! Pairwise gluing in the gauge of a distinguished vertex.
The two missing boundary exponents are chosen to restore balance.
They have no effect on a product in this gauge. -/
namespace Sic4.Anchor.Graph
open Finset Link
open scoped Classical

set_option maxHeartbeats 1500000
set_option maxRecDepth 3500

def flux (f : Spoke → ℤ) : Filling → ℤ
  | .empty => 0
  | .single u => f u
  | .pair u v _ => f u + f v

def towardB (d : Diagram) := flux Spoke.y d.fill + d.power
def towardC (d : Diagram) := flux Spoke.z d.fill - d.power

def rim (U : Type) (x y z : ℤ) : Arcs (Fin 3 ⊕ U) :=
  bundle (.inl 0) (.inl 1) x ++ bundle (.inl 0) (.inl 2) y ++
    bundle (.inl 1) (.inl 2) z

def glued (d e : Diagram) : Arcs (Fin 3 ⊕ (Aux d.fill ⊕ Aux e.fill)) :=
  both d.fill e.fill ++ rim _ (towardB d - towardB e) (towardC d - towardC e)
    (d.power - e.power)

noncomputable section
variable (S : SIC) (p : Triple)

theorem rim_val {U : Type} (l : U → Label) (x y z : ℤ) :
    mono S p.a (assign p l) (rim _ x y z) = tau S p ^ z := by
  rw [rim,mono_append,mono_append,mono_bundle,mono_bundle,mono_bundle]
  change directed S p.a p.a p.b x * directed S p.a p.a p.c y *
    directed S p.a p.b p.c z = _
  rw [back S _ _ p.ab, back S _ _ p.ac, front,one_mul,one_mul]

theorem glued_val (d e : Diagram) :
    (∑ l, mono S p.a (assign p l) (glued d e)) =
      d.val S p * star (e.val S p) := by
  simp only [glued,mono_append,rim_val,← sum_mul,both_val]
  have sp : star (tau S p ^ e.power) = (tau S p ^ e.power)⁻¹ := by
    change starRingEnd ℂ (tau S p ^ e.power) = _
    rw [map_zpow₀]
    change star (tau S p) ^ e.power = _
    rw [← inv_eq_of_mul_eq_one_right (tau_unit S p), inv_zpow]
  rw [Diagram.val,Diagram.val,star_mul,sp,sub_eq_add_neg,zpow_add₀ (tau_ne S p),zpow_neg]
  ring

theorem glued_sum (d e : Diagram) (bal : Balanced (glued d e)) :
    (∑ s, d.val S (sample s) * star (e.val S (sample s))) =
      (Real.sqrt 5 : ℂ)^(glued d e).length * homDistinct S (glued d e) := by
  unfold homDistinct
  rw [mul_sum]
  refine sum_congr rfl fun s _ => ?_
  rw [← glued_val,mul_sum]
  refine sum_congr ?_ fun _ _ => cancel_gauge S _ _ _ bal
  congr 1
  exact Subsingleton.elim _ _

theorem gram_entry {n : ℕ} (d : Rows n) (i j : Fin n) (h : Balanced (glued (d i) (d j))) :
    realGram (values d S) i j =
      (Real.sqrt 5)^(glued (d i) (d j)).length *
        (homDistinct S (glued (d i) (d j))).re := by
  simp only [realGram,values,Matrix.of_apply,← Complex.re_sum,glued_sum S _ _ h,
    ← Complex.ofReal_pow,Complex.re_ofReal_mul]

/-- Every entry of a Gram difference is a single scaled graph difference
with only the anchor labels required to be distinct. -/
theorem gram_delta {n : ℕ} (d : Rows n) (i j : Fin n) (h : Balanced (glued (d i) (d j))) :
    (realGram (values d S) - realGram (values d standard)) i j =
      (Real.sqrt 5)^((glued (d i) (d j)).length % 2) *
        deltaDistinct S (glued (d i) (d j)) := by
  simp only [Pi.sub_apply, gram_entry _ _ _ _ h, ← mul_sub,
    ← Complex.sub_re, scaled_distinct]

end
end Sic4.Anchor.Graph

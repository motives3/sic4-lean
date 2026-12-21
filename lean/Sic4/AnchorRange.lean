import Sic4.AnchorSeparation
import Sic4.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! No assumption that the dyadic parameter matrix is invertible is necessary. -/
noncomputable section
namespace Sic4.Anchor

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]

/-- Every parameter yielding a compression satisfying the two-by-two
inequalities vanishes, including parameters outside the initially known
image of the change of coordinates. -/
theorem parameter_zero (R E : ι → ι → κ → ℝ)
    (hsize : Fintype.card ι ≤ 676)
    (hG : frobeniusSq (gramError R) ≤ 1 / 16)
    (ht : sqNorm (traceVector R) ≤ 1 / 16)
    (he : coeffSq E ≤ 1 / 10000)
    (T : Module.End ℝ (κ → ℝ)) (B : (κ → ℝ) → ι → ι → ℝ)
    (relation : ∀ v, B (T v) = compressed R E v)
    (w : κ → ℝ)
    (physical : ∀ i j, B w i j ^ 2 ≤ B w i i * B w j j) : w = 0 := by
  have B0 : B 0 = 0 := by
    have e := relation 0
    rw [map_zero] at e
    rw [e]
    funext i j
    simp [compressed,evaluate]
  have inj : Function.Injective T := by
    intro x y eq
    apply sub_eq_zero.mp
    refine direction_eq_zero R E hsize hG ht he (x-y) ?_
    rw [← relation,map_sub,eq,sub_self,B0]
    intro i j
    simp
  obtain ⟨v,rfl⟩ := (LinearMap.injective_iff_surjective.mp inj) w
  rw [relation] at physical
  rw [direction_eq_zero R E hsize hG ht he v physical,map_zero]

end Sic4.Anchor

import Sic4.GoodEdges
import Sic4.PhasePower
import Sic4.PhaseDescent

/-! Recovering the phase field from products along edges. -/
noncomputable section
namespace Sic4.SIC

variable (S : SIC)

/-- A subfield containing the edge products, the sixteenth roots of
unity and the positive square root of five contains all the phases
if the good edges connect the labels. -/
theorem phase_field_of_connected
    (paths : ∀ i j, Relation.ReflTransGen S.GoodEdge i j)
    (F : Subfield ℂ) (sq : (Real.sqrt 5 : ℂ) ∈ F)
    (roots : ∀ z : ℂ, z ^ 16 = 1 → z ∈ F)
    (edge : ∀ i j, i ≠ j → S.edgePhaseProduct i j ∈ F) (i j k : Label) :
    S.trianglePhase i j k ∈ F := by
  have allEdges (x y : Label) : S.edgePhaseProduct x y ∈ F := by
    by_cases h : x = y
    · simp [edgePhaseProduct,h]
    exact edge x y h
  let p (x : Label × Label × Label) := S.trianglePhase x.1 x.2.1 x.2.2
  have pow (x) : p x ^ 16 ∈ F := by
    unfold p
    rw [trianglePhase_pow_sixteen]
    exact F.mul_mem (F.mul_mem (allEdges _ _) (allEdges _ _)) (allEdges _ _)
  have noSigns (σ : ℂ →+* ℂ) (hf : ∀ x ∈ F, σ x = x)
      (hs : ∀ x, σ (p x) = p x ∨ σ (p x) = -p x) : ∀ x, σ (p x) = p x :=
    fun x => S.phase_sign_fixed paths σ (hf _ sq) (fun u v w => hs (u,v,w)) x.1 x.2.1 x.2.2
  apply complex_descent F _ (phase_algebraic F _ (pow (i,j,k)))
  exact fun σ hf => phase_power_descent F roots p
    (fun _ => S.trianglePhase_ne_zero _ _ _) pow noSigns σ hf (i,j,k)

end Sic4.SIC

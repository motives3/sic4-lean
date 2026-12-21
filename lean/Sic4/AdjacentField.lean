import Sic4.AdjacentSigns
import Sic4.EdgePhaseField

/-! Field recovery uses only powers of the marked phases. -/
noncomputable section
namespace Sic4.SIC
variable (S : SIC)

private theorem all_from_mark {a : Label} (F : Subfield ℂ)
    (h : ∀ i j, S.trianglePhase a i j ∈ F) (i j k : Label) : S.trianglePhase i j k ∈ F := by
  have eq := S.phase_faces a i j k
  rw [← mul_div_cancel_left₀ (S.trianglePhase i j k) (S.trianglePhase_ne_zero a i k),eq]
  exact F.div_mem (F.mul_mem (h _ _) (h _ _)) (h _ _)

/-- The square field at one mark suffices. No roots of unity need
to be adjoined for this conclusion. -/
theorem phase_field_of_squares {a b c : Label} (ab : S.GoodEdge a b) (ac : S.GoodEdge a c)
    (bc : b ≠ c) (F : Subfield ℂ) (sq : (Real.sqrt 5 : ℂ) ∈ F)
    (powers : ∀ i j, S.trianglePhase a i j ^ 2 ∈ F) (i j k : Label) :
    S.trianglePhase i j k ∈ F := by
  apply S.all_from_mark (a := a) F _ i j k
  intro u v
  apply complex_descent F _
  · apply IsAlgebraic.of_pow (n := 2) (by decide)
    exact isAlgebraic_algebraMap (R := F) (A := ℂ) ⟨_,powers u v⟩
  intro σ fix
  apply S.phase_sign_fixed_pair ab ac bc σ (fix _ sq) _ u v
  intro x y
  apply sq_eq_sq_iff_eq_or_eq_neg.mp
  rw [← map_pow,fix _ (powers _ _)]

/-- Only powers of the marked phases are needed, along with
the square root of five and all sixteenth roots of unity. -/
theorem phase_field_of_powers {a b c : Label} (ab : S.GoodEdge a b) (ac : S.GoodEdge a c)
    (bc : b ≠ c) (F : Subfield ℂ) (sq : (Real.sqrt 5 : ℂ) ∈ F)
    (roots : ∀ z : ℂ, z ^ 16 = 1 → z ∈ F)
    (powers : ∀ i j, S.trianglePhase a i j ^ 16 ∈ F) (i j k : Label) :
    S.trianglePhase i j k ∈ F := by
  apply S.all_from_mark (a := a) F _ i j k
  intro u v
  let p (x : Label × Label) := S.trianglePhase a x.1 x.2
  have step (σ : ℂ →+* ℂ) (hf : ∀ x ∈ F, σ x = x)
      (hs : ∀ x, σ (p x) = p x ∨ σ (p x) = -p x) : ∀ x, σ (p x) = p x :=
    fun x => S.phase_sign_fixed_pair ab ac bc σ (hf _ sq) (fun l m => hs (l,m)) x.1 x.2
  apply complex_descent F _ (phase_algebraic F _ (powers u v))
  exact fun σ hf => phase_power_descent F roots p
    (fun _ => S.trianglePhase_ne_zero _ _ _) (fun _ => powers _ _) step σ hf (u,v)

theorem phase_field_of_good_pair {a b c : Label} (ab : S.GoodEdge a b) (ac : S.GoodEdge a c)
    (bc : b ≠ c) (F : Subfield ℂ) (sq : (Real.sqrt 5 : ℂ) ∈ F)
    (roots : ∀ z : ℂ, z ^ 16 = 1 → z ∈ F)
    (edge : ∀ i j, i ≠ j → S.edgePhaseProduct i j ∈ F) (i j k : Label) :
    S.trianglePhase i j k ∈ F := by
  have allEdges (x y : Label) : S.edgePhaseProduct x y ∈ F := by
    by_cases h : x = y
    · simp [edgePhaseProduct,h]
    exact edge x y h
  apply S.phase_field_of_powers ab ac bc F sq roots _ i j k
  intro x y
  rw [trianglePhase_pow_sixteen]
  exact F.mul_mem (F.mul_mem (allEdges _ _) (allEdges _ _)) (allEdges _ _)

end Sic4.SIC

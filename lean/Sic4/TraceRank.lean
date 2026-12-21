import Sic4.Basic
import Mathlib.LinearAlgebra.Trace
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith

/-! Dimension and cyclotomic inputs to the order-five obstruction. -/

noncomputable section
namespace Sic4
open Matrix
open scoped Matrix

/-- An idempotent has integral trace, and vanishes if its trace vanishes. -/
theorem idem_trace (E : Mat) (h : E * E = E) :
    ∃ n : ℕ, E.trace = n ∧ (n = 0 → E = 0) := by
  let L : Vec →ₗ[ℂ] Vec := E.toLin'
  let R := LinearMap.range L
  have sqL : L.comp L = L := by
    change E.toLin'.comp E.toLin' = E.toLin'
    rw [← Matrix.toLin'_mul, h]
  have rev : L.rangeRestrict.comp R.subtype = LinearMap.id := by
    apply LinearMap.ext
    rintro ⟨x, y, rfl⟩
    exact Subtype.ext (LinearMap.congr_fun sqL y)
  refine ⟨Module.finrank ℂ R, ?_, ?_⟩
  · rw [← Matrix.trace_toLin'_eq]
    change LinearMap.trace ℂ Vec (R.subtype.comp L.rangeRestrict) = _
    rw [LinearMap.trace_comp_comm', rev, LinearMap.trace_id]
  · intro hn
    have hr : R = ⊥ := Submodule.finrank_eq_zero.mp hn
    have hl : E.toLin' = 0 := LinearMap.range_eq_bot.mp hr
    exact Matrix.toLin'.injective (by rw [hl, map_zero])

theorem fifth_root_exists : ∃ z : ℂ, z ^ 5 = 1 ∧ z ≠ 1 := by
  let r := (Real.sqrt 5 - 1) / 2
  have hr : r ^ 2 + r = 1 := by
    dsimp [r]
    linear_combination Real.sq_sqrt (by norm_num : (5 : ℝ) ≥ 0) / 4
  let s := Real.sqrt (1 - (r / 2)^2)
  have hs : s ^ 2 = 1 - (r / 2)^2 := by
    apply Real.sq_sqrt
    nlinarith [sq_nonneg (r + 1)]
  let z : ℂ := (r : ℂ) / 2 + (s : ℂ) * Complex.I
  have h1 : (r : ℂ) ^ 2 + (r : ℂ) = 1 := by exact_mod_cast hr
  have h2 : (s : ℂ)^2 = 1 - ((r : ℂ) / 2)^2 := by exact_mod_cast hs
  have hz : z ^ 2 - (r : ℂ) * z + 1 = 0 := by
    dsimp [z]
    linear_combination (s : ℂ)^2 * Complex.I_sq - h2
  have g : z ^ 4 + z ^ 3 + z ^ 2 + z + 1 = 0 := by
    linear_combination (z^2 + ((r : ℂ) + 1)*z + 1) * hz + z^2 * h1
  refine ⟨z, ?_, ?_⟩
  · linear_combination (z-1)*g
  · intro he
    rw [he] at g
    norm_num at g

end Sic4

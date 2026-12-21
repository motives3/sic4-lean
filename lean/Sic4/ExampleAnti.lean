import Sic4.ExampleOrbit

/-! Complex conjugation fixes the real Walsh seed orbit pointwise and
changes one or two of the signs in each of the other seed orbits. -/

noncomputable section
namespace Sic4
namespace Walsh

private def flipBit (b : Fin 2) : Fin 2 := if b = 0 then 1 else 0

private def reflected (i : Index) : Index :=
  let a := i.2.1
  let b := i.2.2
  (i.1, ![(a,b), (flipBit a,flipBit b), (a,flipBit b), (flipBit a,b)] i.1)

private theorem reflect_twice (i : Index) : reflected (reflected i) = i := by
  rcases i with ⟨k,a,b⟩
  fin_cases k <;> fin_cases a <;> fin_cases b <;> rfl

/-- Label action of ordinary complex conjugation in the Walsh coordinates. -/
def reflection : Equiv.Perm Label :=
  decode.trans ((show Equiv.Perm Index from
    ⟨reflected,reflected,reflect_twice,reflect_twice⟩).trans decode.symm)

theorem reflection_decode (i : Label) : decode (reflection i) = reflected (decode i) :=
  decode.apply_symm_apply _

theorem reflection_period (i : Label) : reflection (reflection i) = i := by
  apply decode.injective
  rw [reflection_decode, reflection_decode, reflect_twice]

theorem reflection_fixed (i : Label) : reflection i = i ↔ (decode i).1 = 0 := by
  rw [← decode.injective.eq_iff, reflection_decode]
  generalize decode i = j
  rcases j with ⟨k,a,b⟩
  fin_cases k <;> fin_cases a <;> fin_cases b <;> decide

private def antiPhase (i : Index) : ℂ := if i.1 = 0 then 1 else -1

set_option maxHeartbeats 1500000 in
private theorem anti_raw (x : ℝ) (i : Index) :
    star (raw x i) = antiPhase i • raw x (reflected i) := by
  rcases i with ⟨k,a,b⟩
  funext j
  fin_cases k <;> fin_cases a <;> fin_cases b <;> fin_cases j <;>
    simp [raw, seed, masked, antiPhase, reflected, flipBit, sgn, Complex.star_def]

theorem reflection_action (i : Label) :
    ∃ z : ℂ, Complex.normSq z = 1 ∧ star (standard.v i) = z • standard.v (reflection i) := by
  refine ⟨antiPhase (decode i), ?_, ?_⟩
  · unfold antiPhase
    split <;> simp
  · change star ((normalizer : ℂ) • raw amplitude (decode i)) =
      antiPhase (decode i) • ((normalizer : ℂ) • raw amplitude (decode (reflection i)))
    have real (v : Vec) : star ((normalizer : ℂ) • v) = (normalizer : ℂ) • star v := by
      funext j
      simp [Complex.star_def, mul_comm]
    rw [real, anti_raw, reflection_decode, smul_comm]

end Walsh

theorem standard_conjugate :
    ∃ σ : Equiv.Perm Label, ∀ i, ∃ z : ℂ,
      Complex.normSq z = 1 ∧ star (standard.v i) = z • standard.v (σ i) :=
  ⟨Walsh.reflection, Walsh.reflection_action⟩

end Sic4

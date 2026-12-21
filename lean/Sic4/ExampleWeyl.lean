import Sic4.ExampleOrbit

/-! A normalized Weyl pair for the standard SIC. After a common rephasing,
the monomial generator and its three-cycle conjugate have fourth power one. -/

noncomputable section
namespace Sic4

open Complex Matrix
open scoped Matrix

/-- Two unitaries satisfying the dimension-four Weyl relation. -/
structure WeylPair (X Y : Mat) : Prop where
  unit_X : Xᴴ * X = 1
  unit_Y : Yᴴ * Y = 1
  fourth_X : X ^ 4 = 1
  fourth_Y : Y ^ 4 = 1
  commute : Y * X = I • (X * Y)

/-- The sixteen projective translates of one fiducial are precisely the SIC,
in any choice of coordinates and with arbitrary label phases. -/
def SIC.WeylCovariant (S : SIC) : Prop :=
  ∃ (X Y : Mat) (a : Label) (e : Fin 4 × Fin 4 ≃ Label), WeylPair X Y ∧
    ∀ p : Fin 4 × Fin 4, ∃ c : ℂ, normSq c = 1 ∧
      (X ^ p.1.val * Y ^ p.2.val) *ᵥ S.v a = c • S.v (e p)

namespace SIC.PermutesRays

variable {S : SIC} {U V : Mat} {σ τ : Equiv.Perm Label}

theorem comp (h : S.PermutesRays U σ) (k : S.PermutesRays V τ) :
    S.PermutesRays (U * V) (σ * τ) := by
  intro i
  obtain ⟨z, hz, he⟩ := k i
  obtain ⟨w, hw, hf⟩ := h (τ i)
  refine ⟨z * w, by rw [map_mul, hz, hw, one_mul], ?_⟩
  rw [← mulVec_mulVec, he, mulVec_smul, hf, smul_smul, Equiv.Perm.mul_apply]

theorem pow (h : S.PermutesRays U σ) (m : ℕ) :
    S.PermutesRays (U ^ m) (σ ^ m) := by
  induction m with
  | zero =>
    intro i
    exact ⟨1, by simp, by simp⟩
  | succ m ih => rw [pow_succ, pow_succ]; exact ih.comp h

theorem scale (h : S.PermutesRays U σ) {c : ℂ} (hc : normSq c = 1) :
    S.PermutesRays (c • U) σ := by
  intro i
  obtain ⟨z, hz, he⟩ := h i
  refine ⟨c * z, by rw [map_mul, hz, hc, one_mul], ?_⟩
  rw [smul_mulVec, he, smul_smul]

end SIC.PermutesRays

namespace Walsh

/-- The factor compensating for the fourth power −1 of the monomial lifts. -/
def eighth : ℂ := (Real.sqrt 2 : ℂ) * (1 + I) / 2

theorem eighth_sq : eighth ^ 2 = I := by
  rw [eighth, div_pow, mul_pow, ← ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num [add_sq, I_sq]
  ring

theorem eighth_norm : normSq eighth = 1 := by
  have hn := congrArg normSq eighth_sq
  rw [map_pow, normSq_I] at hn
  nlinarith [normSq_nonneg eighth]

theorem eighth_fourth : eighth ^ 4 = -1 := by
  rw [show 4 = 2 * 2 by rfl, pow_mul, eighth_sq, I_sq]

def twin : Mat := rot * twist * rot ^ 2

theorem twin_apply (v : Vec) : twin *ᵥ v = ![I * v 2, -I * v 3, v 0, v 1] := by
  rw [twin, sq, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec,
    rot_apply, twist_apply, rot_apply, rot_apply]
  rfl

theorem twist_fourth : twist ^ 4 = -1 := by
  have act (v : Vec) : (twist ^ 4) *ᵥ v = (-1 : Mat) *ᵥ v := by
    rw [pow_mul _ 2 2, sq, sq, neg_mulVec, one_mulVec]
    funext j
    fin_cases j <;> simp [← mulVec_mulVec, twist_apply, ← mul_assoc, I_mul_I]
  exact Matrix.ext_of_mulVec_single (fun _ => act _)

theorem twin_fourth : twin ^ 4 = -1 := by
  have act (v : Vec) : (twin ^ 4) *ᵥ v = (-1 : Mat) *ᵥ v := by
    rw [pow_mul _ 2 2, sq, sq, neg_mulVec, one_mulVec]
    funext j
    fin_cases j <;> simp [← mulVec_mulVec, twin_apply, ← mul_assoc, I_mul_I]
  exact Matrix.ext_of_mulVec_single (fun _ => act _)

theorem twisted_commutation : twin * twist = I • (twist * twin) := by
  have act (v : Vec) : (twin * twist) *ᵥ v = (I • (twist * twin)) *ᵥ v := by
    funext j
    fin_cases j <;> simp [← mulVec_mulVec, smul_mulVec, twin_apply, twist_apply,
      ← mul_assoc, I_mul_I]
  exact Matrix.ext_of_mulVec_single (fun _ => act _)

private theorem scale_unit (U : Mat) (hu : Uᴴ * U = 1) :
    (eighth • U)ᴴ * (eighth • U) = 1 := by
  rw [conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.star_def,
    ← normSq_eq_conj_mul_self, eighth_norm, ofReal_one, one_smul, hu]

private theorem unit_prod {U V : Mat} (h : Uᴴ * U = 1) (k : Vᴴ * V = 1) :
    (U * V)ᴴ * (U * V) = 1 := by
  rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ, h, one_mul, k]

theorem standard_pair : WeylPair (eighth • twist) (eighth • twin) := by
  refine ⟨scale_unit _ twist_unitary, scale_unit _ ?_, ?_, ?_, ?_⟩
  · rw [twin, sq]
    exact unit_prod (unit_prod rot_unitary twist_unitary) (unit_prod rot_unitary rot_unitary)
  · rw [smul_pow, eighth_fourth, twist_fourth, neg_one_smul, neg_neg]
  · rw [smul_pow, eighth_fourth, twin_fourth, neg_one_smul, neg_neg]
  · rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, twisted_commutation,
      smul_smul, smul_comm, smul_smul eighth]

theorem rot_rays : standard.PermutesRays rot cycle := by
  intro i
  refine ⟨1, by simp, ?_⟩
  change rot *ᵥ ((normalizer : ℂ) • raw amplitude (decode i)) =
    (1 : ℂ) • ((normalizer : ℂ) • raw amplitude (decode (cycle i)))
  rw [mulVec_smul, rot_action, one_smul]

theorem twist_rays : standard.PermutesRays twist switch := by
  intro i
  refine ⟨phase i, phase_unit i, ?_⟩
  change twist *ᵥ ((normalizer : ℂ) • raw amplitude (decode i)) =
    phase i • ((normalizer : ℂ) • raw amplitude (decode (switch i)))
  rw [mulVec_smul, twist_action, smul_comm]

def twinPerm : Equiv.Perm Label := cycle * switch * cycle ^ 2

theorem twin_rays : standard.PermutesRays twin twinPerm :=
  (rot_rays.comp twist_rays).comp (rot_rays.pow 2)

def weylLabel (p : Fin 4 × Fin 4) : Label := (switch ^ p.1.val * twinPerm ^ p.2.val) 0

theorem weylLabel_bijective : Function.Bijective weylLabel := by
  refine (Fintype.bijective_iff_surjective_and_card _).mpr ⟨?_, by decide⟩
  intro i
  fin_cases i
  · exact ⟨(0, 0), rfl⟩
  · exact ⟨(2, 0), rfl⟩
  · exact ⟨(0, 2), rfl⟩
  · exact ⟨(2, 2), rfl⟩
  · exact ⟨(1, 0), rfl⟩
  · exact ⟨(3, 0), rfl⟩
  · exact ⟨(1, 2), rfl⟩
  · exact ⟨(3, 2), rfl⟩
  · exact ⟨(0, 3), rfl⟩
  · exact ⟨(2, 3), rfl⟩
  · exact ⟨(0, 1), rfl⟩
  · exact ⟨(2, 1), rfl⟩
  · exact ⟨(3, 3), rfl⟩
  · exact ⟨(1, 3), rfl⟩
  · exact ⟨(3, 1), rfl⟩
  · exact ⟨(1, 1), rfl⟩

end Walsh

open Walsh

theorem standard_weyl_covariant : standard.WeylCovariant := by
  refine ⟨_, _, 0, Equiv.ofBijective weylLabel weylLabel_bijective, standard_pair, ?_⟩
  intro p
  exact (((twist_rays.scale eighth_norm).pow p.1.val).comp
    ((twin_rays.scale eighth_norm).pow p.2.val)) 0

end Sic4

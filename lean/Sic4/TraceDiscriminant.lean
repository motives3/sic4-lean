import Sic4.QuadraticField
import Sic4.ReciprocalRank
import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-! The discriminant of the trace Gram matrix detects √5.
A diagonal gauge realizes the original Gram matrix over the oriented
trace field. Its rank is recovered from the idempotent trace there. -/

noncomputable section
namespace Sic4
open Matrix
open scoped Matrix

private theorem fixed_rank {K : Type*} [Field K] [CharZero K]
    (A : Matrix Label Label K) (ha : A*A = (4:K) • A) (diag : ∀ i, A i i = 1) :
    A.rank = 4 := by
  have tr : A.trace = 16 := by
    simp [Matrix.trace, diag, Label]
  have proj : LinearMap.IsProj (LinearMap.range A.toLin') ((1/4:K) • A.toLin') := by
    constructor
    · exact fun x => Submodule.smul_mem _ _ (LinearMap.mem_range_self _ x)
    · rintro _ ⟨x, rfl⟩
      rw [LinearMap.smul_apply, ← LinearMap.comp_apply, ← Matrix.toLin'_mul, ha,
        map_smul, LinearMap.smul_apply, smul_smul, one_div, inv_mul_cancel₀ (by norm_num), one_smul]
  have h := proj.trace
  rw [map_smul, Matrix.trace_toLin'_eq, tr, smul_eq_mul] at h
  have eq : (A.rank : K) = (4:K) := h.symm.trans (by norm_num)
  exact_mod_cast eq

namespace SIC
variable (S : SIC)

/-- All entries are rational functions of the oriented triples at a single mark. -/
def fieldGram (a : Label) : Matrix Label Label S.orientedField :=
  Matrix.of fun i j =>
    ⟨S.triple a i j / S.triple a i i, div_mem (S.mem_orientedField a i j)
      (S.mem_orientedField a i i)⟩

theorem fieldGram_val (a i j : Label) :
    (S.fieldGram a i j).val = overlap (S.v i) (S.v j) *
      (overlap (S.v j) (S.v a) / overlap (S.v i) (S.v a)) := by
  change S.triple a i j / S.triple a i i = _
  rw [triple, triple, S.unit, mul_one, mul_assoc,
    mul_div_mul_left _ _ (S.overlap_nonzero a i), mul_div_assoc]

theorem fieldGram_diag (a i : Label) : S.fieldGram a i i = 1 := by
  apply Subtype.ext
  rw [S.fieldGram_val, S.unit, div_self (S.overlap_nonzero _ _), one_mul]
  rfl

theorem fieldGram_pair (a i j : Label) (d : i ≠ j) :
    S.fieldGram a i j * S.fieldGram a j i = 1/5 := by
  apply S.orientedField.subtype.injective
  rw [map_mul,map_div₀,map_one,map_ofNat]
  change (S.fieldGram a i j).val * (S.fieldGram a j i).val = _
  rw [S.fieldGram_val, S.fieldGram_val, mul_mul_mul_comm,
    div_mul_div_cancel₀ (S.overlap_nonzero i a), div_self (S.overlap_nonzero _ _), mul_one]
  exact S.reciprocal.angle i j d

theorem fieldGram_square (a : Label) :
    S.fieldGram a * S.fieldGram a = (4:S.orientedField) • S.fieldGram a := by
  apply Matrix.ext
  intro i j
  apply S.orientedField.subtype.injective
  rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, map_sum, map_mul, map_ofNat]
  have he (k : Label) : S.orientedField.subtype (S.fieldGram a i k * S.fieldGram a k j) =
      S.reciprocal.gram i k * S.reciprocal.gram k j *
      (overlap (S.v j) (S.v a) / overlap (S.v i) (S.v a)) := by
    rw [map_mul]
    change (S.fieldGram a i k).val * (S.fieldGram a k j).val = _
    rw [S.fieldGram_val, S.fieldGram_val, mul_mul_mul_comm, mul_comm (_ / _),
      div_mul_div_cancel₀ (S.overlap_nonzero k a)]
    rfl
  rw [Finset.sum_congr rfl (fun k _ => he k), ← Finset.sum_mul,
    S.reciprocal.gram_square S.reciprocal.forced_angle, mul_assoc]
  exact congrArg (fun z : ℂ => 4*z) (S.fieldGram_val a i j).symm

theorem fieldGram_rank (a : Label) : (S.fieldGram a).rank = 4 :=
  fixed_rank _ (S.fieldGram_square a) (S.fieldGram_diag a)

theorem oriented_model (a : Label) :
    ∃ R : Reciprocal S.orientedField (1/5), R.gramMatrix = S.fieldGram a :=
  Reciprocal.of_gram_rank_le _ (S.fieldGram_rank a).le (S.fieldGram_diag a)
    (S.fieldGram_pair a) (by norm_num)

end SIC

namespace Reciprocal

private abbrev Pos := Fin 4 × Fin 4

private theorem swap_sign : Equiv.Perm.sign (Equiv.prodComm (Fin 4) (Fin 4)) = 1 := by
  let s (i j : Fin 4) : Equiv.Perm Pos := Equiv.swap (i,j) (j,i)
  have he : Equiv.prodComm (Fin 4) (Fin 4) =
      s 0 1 * s 0 2 * s 0 3 * s 1 2 * s 1 3 * s 2 3 := by
    apply Equiv.ext
    unfold s
    decide
  rw [he]
  simp only [map_mul, s, Equiv.Perm.sign_swap (by decide : ((0,1) : Pos) ≠ (1,0)),
    Equiv.Perm.sign_swap (by decide : ((0,2) : Pos) ≠ (2,0)),
    Equiv.Perm.sign_swap (by decide : ((0,3) : Pos) ≠ (3,0)),
    Equiv.Perm.sign_swap (by decide : ((1,2) : Pos) ≠ (2,1)),
    Equiv.Perm.sign_swap (by decide : ((1,3) : Pos) ≠ (3,1)),
    Equiv.Perm.sign_swap (by decide : ((2,3) : Pos) ≠ (3,2))]
  decide

variable {K : Type*} [Field K] [CharZero K] (R : Reciprocal K (1/5))

def flattened : Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) K :=
  Matrix.of fun i p => R.P (finProdFinEquiv i) p.1 p.2

omit [CharZero K] in
private theorem gram_det {ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι K)
    (σ : Equiv.Perm ι) (hσ : Equiv.Perm.sign σ = 1)
    (u v : ι → K) (hd : v ⬝ᵥ u = 4) (hc : Fintype.card ι = 16)
    (he : M * (M.submatrix id σ)ᵀ =
      (4/5:K) • ((1 : Matrix ι ι K) + replicateCol Unit u * replicateRow Unit v)) :
    M.det ^ 2 = (4/5:K)^16 * 5 := by
  have eq := congrArg Matrix.det he
  rw [det_mul, det_transpose, det_permute', hσ, det_smul, hc,
    det_one_add_replicateCol_mul_replicateRow, hd] at eq
  simpa only [sq M.det, show (1+4:K) = 5 by norm_num,
    Units.val_one,Int.cast_one,one_mul] using eq

theorem flattened_det_sq : R.flattened.det ^ 2 = (4/5:K)^16 * 5 := by
  let σ : Equiv.Perm Pos := Equiv.prodComm _ _
  let u : Pos → K := fun _ => 1/4
  let v : Pos → K := fun _ => 1
  have he : R.flattened * (R.flattened.submatrix id σ)ᵀ =
      (4/5:K) • ((1 : Matrix Pos Pos K) + replicateCol Unit u * replicateRow Unit v) := by
    ext i j
    have lhs : (R.flattened * (R.flattened.submatrix id σ)ᵀ) i j =
        (R.P (finProdFinEquiv i) * R.P (finProdFinEquiv j)).trace := by
      simp only [Matrix.mul_apply, Fintype.sum_prod_type, flattened, of_apply, transpose_apply,
        submatrix_apply, id_eq, σ, Equiv.prodComm_apply, Matrix.trace, diag_apply, Prod.swap_prod_mk]
    rw [lhs, R.tr_pair, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply,
      Matrix.mul_apply]
    simp only [smul_eq_mul, Equiv.apply_eq_iff_eq, Fintype.sum_unique, replicateCol_apply,
      replicateRow_apply,u,v]
    split <;> norm_num
  have dot : v ⬝ᵥ u = 4 := by
    simp [dotProduct,v,u,Pos]
    norm_num
  exact gram_det R.flattened σ swap_sign u v dot (by decide) he

end Reciprocal

namespace SIC

/-- The nonzero discriminant square root lies in the oriented field.
Since it is real, it belongs to the field of real parts. -/
theorem sqrt_five_mem (S : SIC) : Real.sqrt 5 ∈ S.realTripleField := by
  obtain ⟨R,_⟩ := S.oriented_model 0
  let d := R.flattened.det / (4/5:S.orientedField)^8
  have ds : d ^ 2 = 5 := by
    unfold d
    rw [div_pow,R.flattened_det_sq,← pow_mul]
    change (4/5:S.orientedField)^16*5/(4/5)^16 = 5
    rw [mul_comm,mul_div_cancel_right₀ _ (by norm_num)]
  have ds' := congrArg S.orientedField.subtype ds
  rw [map_pow,map_ofNat] at ds'
  have eq : d.val ^ 2 = ((Real.sqrt 5:ℂ)) ^ 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5),Complex.ofReal_ofNat]
    exact ds'
  rw [← S.orientedField_ofReal]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp eq with h|h
  · rw [← h]
    exact d.property
  · have m := d.property
    rw [h] at m
    exact neg_mem_iff.mp m

end SIC
end Sic4

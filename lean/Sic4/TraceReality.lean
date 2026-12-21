import Sic4.TraceDiscriminant

/-! No real place of the real trace field splits in the quadratic extension.
The obstruction is an explicit negative value of the trace form. -/
noncomputable section
namespace Sic4
open Matrix
open scoped Matrix

theorem Reciprocal.negative_trace {K : Type*} [Field K] (R : Reciprocal K (1/5)) :
    ∃ f : Label → K, 5 * ∑ i, f i ^ 2 = -8 := by
  let A : MatK K := single 0 1 1 - single 1 0 1
  have t : A.trace = 0 := by
    unfold A
    rw [trace_sub, trace_single_eq_of_ne 0 1 _ (by decide),
      trace_single_eq_of_ne 1 0 _ (by decide),sub_zero]
  have s : (A*A).trace = -2 := by
    change ((single 0 1 1 - single 1 0 1) * A).trace = _
    rw [Matrix.sub_mul, trace_sub, trace_single_mul, trace_single_mul]
    norm_num [A]
  refine ⟨fun i => (A * R.P i).trace,?_⟩
  simp only [sq]
  rw [R.second_moment R.forced_angle, t, s]
  ring

namespace SIC
variable (S : SIC)

theorem no_real_oriented (σ : S.orientedField →+* ℝ) : False := by
  obtain ⟨R,_⟩ := S.oriented_model 0
  obtain ⟨f,h⟩ := R.negative_trace
  have eq := congrArg σ h
  simp only [map_mul,map_sum,map_pow,map_neg,map_ofNat] at eq
  have p := Finset.sum_nonneg (s := Finset.univ) (fun i _ => sq_nonneg (σ (f i)))
  linarith

/-- The square of a purely imaginary generator stays strictly negative
at every real embedding of the real trace field. -/
theorem oriented_totally_imaginary (a i j : Label) (hn : (S.triple a i j).im ≠ 0)
    (σ : S.realTripleField →+* ℝ) :
    σ ⟨-((S.triple a i j).im ^ 2), (S.quadratic_generator a i j hn).2.2.1⟩ < 0 := by
  obtain ⟨R,_⟩ := S.oriented_model 0
  obtain ⟨f,h⟩ := R.negative_trace
  let w := (S.triple a i j).im
  let d : S.realTripleField := ⟨-(w ^ 2),(S.quadratic_generator a i j hn).2.2.1⟩
  let r (k : Label) : S.realTripleField :=
    ⟨(f k).val.re,(S.oriented_coordinates a i j hn _ (f k).property).1⟩
  let t (k : Label) : S.realTripleField :=
    ⟨(f k).val.im/w,(S.oriented_coordinates a i j hn _ (f k).property).2⟩
  have term (k : Label) :
      S.realTripleField.subtype (r k ^ 2 + d * t k ^ 2) =
        ((S.orientedField.subtype (f k)) ^ 2).re := by
    rw [map_add,map_mul,map_pow,map_pow]
    change (f k).val.re ^ 2 + -(w^2) * ((f k).val.im/w)^2 = ((f k).val^2).re
    rw [div_pow, neg_mul, mul_div_cancel₀ _ (pow_ne_zero 2 hn), sq (f k).val, Complex.mul_re]
    ring
  have sum : 5 * ∑ k, (r k ^ 2 + d * t k ^ 2) = -8 := by
    apply S.realTripleField.subtype.injective
    rw [map_mul,map_sum,map_ofNat,map_neg,map_ofNat]
    have eq := congrArg S.orientedField.subtype h
    simp only [map_ofNat,map_neg,map_mul,map_sum,map_pow] at eq
    have e := congrArg Complex.re eq
    rw [Complex.mul_re, ← Complex.coe_reAddGroupHom, map_sum] at e
    norm_num [Complex.coe_reAddGroupHom] at e
    simpa only [term] using e
  have hs := congrArg σ sum
  simp only [map_mul,map_ofNat,map_neg,map_sum,map_add,map_pow] at hs
  change σ d < 0
  by_contra! hge
  have hp := Finset.sum_nonneg (s := Finset.univ) (fun k _ =>
    add_nonneg (sq_nonneg (σ (r k))) (mul_nonneg hge (sq_nonneg (σ (t k)))))
  linarith

end SIC
end Sic4

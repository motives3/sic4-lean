import Sic4.FlipComparison

/-! A field embedding fixing all marked squares respects Hermitian
symmetry after restoring the common row. It need not commute with
conjugation on the whole ambient field. -/
noncomputable section
namespace Sic4.SIC
open Matrix Finset
open scoped Matrix
variable (S : SIC)

theorem signed_image (a : Label) (σ : ℂ →+* ℂ) (act : S.SignAction a σ) :
    ∃ T : Matrix Label Label ℂ, T.rank ≤ 4 ∧ (∀ i, T i i = 1) ∧
      (∀ i j, i ≠ j → T i j * T j i = 1/5) ∧ Tᴴ = T ∧
      ∀ i j, T a i * T i j * T j a = σ (S.triple a i j) := by
  let G := (S.dephaseAt a).signGram
  obtain ⟨T,rt,diag,pair,he⟩ := S.raw_phase_map a σ
  have sg (i j) : T i j = G i j ∨ T i j = -G i j := by
    rw [he]
    rcases act i j with e|e <;> simp [e,S.triple_nz,G]
  have line (i) : T i a = G i a ∧ T a i = G a i := by
    have e : σ (S.triple a i a) = S.triple a i a ∧
        σ (S.triple a a i) = S.triple a a i := by
      simp only [triple, S.unit, mul_one, one_mul, S.overlap_reciprocal]
      split <;> simp [map_ofNat]
    rw [he,he,e.1,e.2,div_self (S.triple_nz a i a),div_self (S.triple_nz a a i),one_mul,one_mul]
    exact ⟨rfl,rfl⟩
  refine ⟨T,rt,diag,pair,?_,?_⟩
  · ext i j
    rw [conjTranspose_apply]
    by_cases ij : i = j
    · subst j
      rw [diag,star_one]
    have adj : star (G j i) = G i j := by
      change star (overlap ((S.dephaseAt a).v j) ((S.dephaseAt a).v i)) =
        overlap ((S.dephaseAt a).v i) ((S.dephaseAt a).v j)
      rw [overlap,overlap, ← Matrix.star_dotProduct]
    apply mul_right_cancel₀ (show T j i ≠ 0 from right_ne_zero_of_mul
      (by rw [pair i j ij]; norm_num : T i j * T j i ≠ 0))
    rw [pair i j ij]
    rcases sg j i with e|e
    · rw [e,adj]; exact (S.dephaseAt a).signGram_pair _ _ ij
    · rw [e,star_neg,neg_mul_neg,adj]; exact (S.dephaseAt a).signGram_pair _ _ ij
  intro i j
  have tr : G a i * G i j * G j a = S.triple a i j :=
    ((S.equivalentVia_iff_triple (S.dephaseAt a) 1 a).mp (S.dephase_equivalent a) i j).symm
  rw [(line i).2,(line j).1,he]
  change G a i * (_ * G i j) * G j a = _
  rw [← mul_assoc, mul_comm (G a i), mul_assoc, mul_assoc, ← mul_assoc (G a i), tr,
    div_mul_cancel₀ _ (S.triple_nz a i j)]

theorem moving_embedding {a : Label} (proper : S.squaredMark a ≠ S.orientedField) :
    ∃ σ : ℂ →+* ℂ, (∀ z ∈ S.squaredMark a, σ z = z) ∧
      ∃ i j, σ (S.triple a i j) ≠ S.triple a i j := by
  by_contra! h
  apply proper
  apply le_antisymm (S.squaredMark_le a)
  rw [← S.orientedMark_eq a,orientedMark]
  apply Subfield.closure_le.mpr
  rintro _ ⟨i,j,rfl⟩
  apply complex_descent (S.squaredMark a) _ _ (fun σ fix => h σ fix i j)
  apply IsAlgebraic.of_pow (n := 2) (by decide)
  exact isAlgebraic_algebraMap (R := S.squaredMark a) (A := ℂ) ⟨_,S.mem_squaredMark a i j⟩

end Sic4.SIC

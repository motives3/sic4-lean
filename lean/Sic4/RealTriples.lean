import Sic4.RealSign

/-! A real Gram gauge on four prescribed labels is detected by the
imaginary parts of the cyclic products through a single anchor. -/

noncomputable section
namespace Sic4.SIC

private theorem fixed_star_iff (z : ℂ) : star z = z ↔ z.im = 0 := by
  rw [Complex.star_def, Complex.conj_eq_iff_im]

private theorem real_iff_square (S : SIC) (i j : Label) (ne : i ≠ j) :
    star (overlap (S.v i) (S.v j)) = overlap (S.v i) (S.v j) ↔
      overlap (S.v i) (S.v j)^2 = 1/5 := by
  have hn : overlap (S.v i) (S.v j) * star (overlap (S.v i) (S.v j)) = 1/5 := by
    rw [Complex.star_def, Complex.mul_conj, S.angle i j ne]
    norm_num
  rw [← hn, sq, mul_right_inj' (S.overlap_nonzero i j), eq_comm]

private theorem real_row (S : SIC) (a i : Label) :
    let T := S.dephaseAt a
    star (overlap (T.v a) (T.v i)) = overlap (T.v a) (T.v i) ∧
    star (overlap (T.v i) (T.v a)) = overlap (T.v i) (T.v a) := by
  intro T
  have row : star (overlap (T.v a) (T.v i)) = overlap (T.v a) (T.v i) := by
    by_cases h : i = a
    · rw [h, T.unit, star_one]
    rw [S.dephase_row a i h]
    simp [Complex.star_def]
  have rev : overlap (T.v i) (T.v a) = star (overlap (T.v a) (T.v i)) :=
    Matrix.star_dotProduct _ _
  exact ⟨row, by rw [rev, row, row]⟩

theorem real_triples_iff (S : SIC) (b : Fin 4 → Label) (hb : Function.Injective b) :
    (∀ i j, (S.triple (b 0) (b i) (b j)).im = 0) ↔
      ∃ T : SIC, S.EquivalentVia T 1 ∧ ∀ i j, i ≠ j →
        overlap (T.v (b i)) (T.v (b j)) ^ 2 = 1/5 := by
  constructor
  · intro real
    let T := S.dephaseAt (b 0)
    have e : S.EquivalentVia T 1 := S.dephase_equivalent _
    refine ⟨T, e, ?_⟩
    intro i j ne
    have eq : S.triple (b 0) (b i) (b j) = T.triple (b 0) (b i) (b j) :=
      (S.equivalentVia_iff_triple T 1 (b 0)).mp e (b i) (b j)
    have h := (fixed_star_iff _).mpr (real i j)
    rw [eq, triple, star_mul, star_mul, (S.real_row (b 0) (b i)).1,
      (S.real_row (b 0) (b j)).2] at h
    apply (T.real_iff_square _ _ (hb.ne ne)).mp
    apply mul_left_cancel₀ (T.overlap_nonzero (b 0) (b i))
    apply mul_right_cancel₀ (T.overlap_nonzero (b j) (b 0))
    linear_combination h
  · rintro ⟨T,e,h⟩ i j
    have real (u v : Fin 4) :
        star (overlap (T.v (b u)) (T.v (b v))) = overlap (T.v (b u)) (T.v (b v)) := by
      by_cases ne : u = v
      · rw [ne, T.unit, star_one]
      exact (T.real_iff_square _ _ (hb.ne ne)).mpr (h u v ne)
    have eq : S.triple (b 0) (b i) (b j) = T.triple (b 0) (b i) (b j) :=
      (S.equivalentVia_iff_triple T 1 (b 0)).mp e (b i) (b j)
    rw [eq, ← fixed_star_iff, triple, star_mul, star_mul, real, real, real]
    ring

end Sic4.SIC

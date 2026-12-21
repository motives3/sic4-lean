import Sic4.Cartan

/-! The diameter-two property propagates a single scale from the
two-label slices of an alternating trilinear array. -/

noncomputable section
namespace Sic4.Reciprocal

variable {K : Type*} [Field K] {c : K} (R : Reciprocal K c)

theorem cartan_slice_nonzero (i j : Label) (ij : i ≠ j) :
    ∃ k, R.cartan i j k ≠ 0 := by
  have third : ∃ k : Label, i ≠ k ∧ j ≠ k := by
    by_cases h : i = 0 ∨ j = 0
    · by_cases g : i = 1 ∨ j = 1
      · exact ⟨2, by unfold Label at *; omega⟩
      · exact ⟨1,not_or.mp g⟩
    · exact ⟨0,not_or.mp h⟩
  obtain ⟨k,ik,jk⟩ := third
  rcases R.cartan_diameter_two i j k ij ik jk with u|⟨l,_,_,_,hl,_⟩
  · exact ⟨k,u⟩
  · exact ⟨l,hl⟩

theorem row_scale (v : Label → Label → Label → K)
    (cyc : ∀ i j k, v i j k = v j k i)
    (sw : ∀ i j k, v i j k = -v i k j)
    (diag : ∀ i k, v i i k = 0)
    (h : ∀ i j, i ≠ j → ∃ z : K, ∀ k, v i j k = z * R.cartan i j k) :
    ∃ z : K, ∀ i j k, v i j k = z * R.cartan i j k := by
  have allpairs (i j : Label) : ∃ z : K, ∀ k, v i j k = z * R.cartan i j k := by
    by_cases ij : i = j
    · subst j
      exact ⟨0,fun k => by rw [diag,zero_mul]⟩
    · exact h i j ij
  choose z hz using allpairs
  have edge (i j k : Label) (ne : R.cartan i j k ≠ 0) : z i j = z i k := by
    apply mul_right_cancel₀ ne
    rw [← hz, sw, hz i k j, R.cartan_swap i k j, mul_neg,neg_neg]
  have row (i j k : Label) (ij : i ≠ j) (ik : i ≠ k) : z i j = z i k := by
    by_cases jk : j = k
    · rw [jk]
    rcases R.cartan_diameter_two i j k ij ik jk with u|⟨l,_,_,_,jl,lk⟩
    · exact edge i j k u
    · exact (edge i j l jl).trans (edge i l k lk)
  have symm (i j : Label) (ij : i ≠ j) : z i j = z j i := by
    obtain ⟨k,ne⟩ := R.cartan_slice_nonzero i j ij
    apply mul_right_cancel₀ ne
    rw [← hz,cyc,sw,hz j i k,R.cartan_swap j i k, ← R.cartan_cycle i j k,mul_neg,neg_neg]
  refine ⟨z 0 1,?_⟩
  intro i j k
  by_cases ij : i = j
  · subst j
    rw [diag,R.cartan_trace,sub_self,zero_mul,Matrix.trace_zero,mul_zero]
  have e : z i j = z 0 1 := by
    by_cases i0 : i = 0
    · subst i
      exact row 0 j 1 ij (by decide)
    exact (row i j 0 ij i0).trans ((symm i 0 i0).trans (row 0 i 1 (Ne.symm i0) (by decide)))
  rw [hz i j k,e]

end Sic4.Reciprocal

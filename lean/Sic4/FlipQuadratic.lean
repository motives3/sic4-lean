import Sic4.FlipAction
import Sic4.FlipStandard

/-! The relative degree over the marked squares is at most two.
The remaining choice, if any, can be made on any prescribed edge. -/
noncomputable section
namespace Sic4.SIC
open Finset
open scoped Classical
variable (S : SIC)

private theorem move_exists {a i b : Label} (out : S.triple a i b ∉ S.squaredMark a) :
    ∃ σ : ℂ →+* ℂ, (∀ z ∈ S.squaredMark a, σ z = z) ∧
      σ (S.triple a i b) ≠ S.triple a i b := by
  by_contra! h
  apply out
  apply complex_descent _ _ _ h
  apply IsAlgebraic.of_pow (n := 2) (by decide)
  exact isAlgebraic_algebraMap (R := S.squaredMark a) (A := ℂ) ⟨_,S.mem_squaredMark a i b⟩

private theorem fixed_reverse (σ : ℂ →+* ℂ) (a i b : Label)
    (fix : σ (S.triple a i b) = S.triple a i b) :
    σ (S.triple a b i) = S.triple a b i := by
  have prod : S.triple a i b * S.triple a b i =
      S.triple a i i * S.triple a b b * S.triple i b b := by
    simp only [triple, S.unit]
    ring
  have diag (x y) : σ (S.triple x y y) = S.triple x y y := by
    rw [triple,S.unit,mul_one,S.overlap_reciprocal]
    split <;> simp [map_ofNat]
  apply mul_left_cancel₀ (S.triple_nz a i b)
  calc
    _ = σ (S.triple a i b * S.triple a b i) := by rw [map_mul,fix]
    _ = _ := by rw [prod,map_mul,map_mul,diag,diag,diag]

/-- Every embedding fixing the squares moves either no entries on
a specified edge, or exactly the entries outside the square field. -/
theorem moved_exact {a b : Label} (ab : a ≠ b) (σ : ℂ →+* ℂ)
    (fix : ∀ z ∈ S.squaredMark a, σ z = z) (m : (S.movedOn a b σ).Nonempty) :
    S.movedOn a b σ = univ.filter (fun j => S.triple a j b ∉ S.squaredMark a) := by
  have ns : ¬ S.IsStandard := by
    intro std
    obtain ⟨j,hj⟩ := m
    apply (mem_filter.mp hj).2
    exact fix _ (by rw [S.standard_squares std a]; exact S.mem_orientedField _ _ _)
  apply Subset.antisymm
  · intro j hj
    exact mem_filter.mpr ⟨mem_univ _,fun p => (mem_filter.mp hj).2 (fix _ p)⟩
  intro j hj
  obtain ⟨τ,f,n⟩ := S.move_exists (mem_filter.mp hj).2
  have ht : j ∈ S.movedOn a b τ := mem_filter.mpr ⟨mem_univ _,n⟩
  rw [S.same_moved ns ab σ τ (S.signs_of_fixed_squares σ fix)
    (S.signs_of_fixed_squares τ f) m ⟨j,ht⟩]
  exact ht

/-- An arbitrary marked triple outside the square field is a generator. -/
theorem generator_of_outside {a i b : Label} (out : S.triple a i b ∉ S.squaredMark a) :
    S.Generates a {S.triple a i b} := by
  have ab : a ≠ b := by
    rintro rfl
    obtain ⟨σ,_,n⟩ := S.move_exists out
    apply n
    rw [triple,S.unit,mul_one,S.overlap_reciprocal]
    split <;> simp [map_ofNat]
  refine ⟨?_,?_⟩
  · intro z hz
    exact ⟨i,b,(mem_singleton.mp hz).symm⟩
  intro F sub gen
  apply S.oriented_of_row ab F (fun j k => sub (S.mem_squaredMark a j k))
  intro j
  apply complex_descent F _
  · apply IsAlgebraic.of_pow (n := 2) (by decide)
    exact isAlgebraic_algebraMap (R := F) (A := ℂ) ⟨_,sub (S.mem_squaredMark a b j)⟩
  intro σ fix
  apply S.fixed_reverse
  by_contra n
  have moved : j ∈ S.movedOn a b σ := mem_filter.mpr ⟨mem_univ _,n⟩
  have inSet : i ∈ S.movedOn a b σ := by
    rw [S.moved_exact ab σ (fun z hz => fix z (sub hz)) ⟨j,moved⟩]
    exact mem_filter.mpr ⟨mem_univ _,out⟩
  exact (mem_filter.mp inSet).2 (fix _ (gen _ (mem_singleton_self _)))

/-- If the fields differ, every prescribed edge has from five to
nine entries outside the square field. -/
theorem outside_count {a b : Label} (ab : a ≠ b) (proper : S.squaredMark a ≠ S.orientedField) :
    let A := univ.filter (fun i => S.triple a i b ∉ S.squaredMark a)
    5 ≤ A.card ∧ A.card ≤ 9 := by
  have ns : ¬ S.IsStandard := fun std => proper (S.standard_squares std a)
  have ex : ∃ i, S.triple a i b ∉ S.squaredMark a := by
    by_contra! h
    apply proper
    apply le_antisymm (S.squaredMark_le a)
    apply S.oriented_of_row ab _ (S.mem_squaredMark a)
    intro i
    apply complex_descent (S.squaredMark a) _
    · apply IsAlgebraic.of_pow (n := 2) (by decide)
      exact isAlgebraic_algebraMap (R := S.squaredMark a) (A := ℂ) ⟨_,S.mem_squaredMark a b i⟩
    exact fun σ fix => S.fixed_reverse σ a i b (fix _ (h i))
  obtain ⟨i,out⟩ := ex
  obtain ⟨σ,fix,n⟩ := S.move_exists out
  have ne : (S.movedOn a b σ).Nonempty := ⟨i,mem_filter.mpr ⟨mem_univ _,n⟩⟩
  have nstd : ¬ (S.dephaseAt a).IsStandard := by
    rintro ⟨_,e⟩
    exact ns ⟨_,(S.dephase_equivalent a).trans e⟩
  obtain ⟨p,sz⟩ := S.moved_polar ab σ (S.signs_of_fixed_squares σ fix)
  dsimp only
  rw [← S.moved_exact ab σ fix ne]
  exact ⟨(S.dephaseAt a).polar_minimum nstd _ (S.mixedColumn_ne a b) p ne,sz⟩

/-- A generator can be chosen on any prescribed edge, with three
different labels even when the extension is trivial. -/
theorem single_generator {a b : Label} (ab : a ≠ b) :
    ∃ i ∈ others a b, S.Generates a {S.triple a i b} := by
  by_cases same : S.squaredMark a = S.orientedField
  · have size := others_card ab
    rw [Fintype.card_coe] at size
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (others a b).card by omega)
    exact ⟨i,hi,fun _ hx => ⟨i,b,(mem_singleton.mp hx).symm⟩,fun F h _ => same ▸ h⟩
  obtain ⟨i,hi⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 5) (S.outside_count ab same).1)
  have out := (mem_filter.mp hi).2
  obtain ⟨σ,_,n⟩ := S.move_exists out
  have ia : i ≠ a := by
    rintro rfl
    apply n
    rw [triple,S.unit,one_mul,S.overlap_reciprocal]
    split <;> simp [map_ofNat]
  have ib : i ≠ b := by
    rintro rfl
    apply n
    rw [triple,S.unit,mul_one,S.overlap_reciprocal]
    split <;> simp [map_ofNat]
  exact ⟨i,mem_erase.mpr ⟨ib,mem_erase.mpr ⟨ia,mem_univ _⟩⟩,S.generator_of_outside out⟩

/-- The extension is finite of degree at most two at every mark. -/
theorem quadratic_square_index (a : Label) :
    Module.Finite (S.squaredMark a) (S.markExtension a) ∧
    Module.finrank (S.squaredMark a) (S.markExtension a) ≤ 2 := by
  let b : Label := if a = 0 then 1 else 0
  have ab : a ≠ b := by unfold b; split <;> simp_all
  obtain ⟨i,_,h⟩ := S.single_generator ab
  simpa only [card_singleton,pow_one] using h.degree

end Sic4.SIC

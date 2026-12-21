import Sic4.Extended
import Mathlib.Algebra.Field.Subfield.Basic

/-! The fields use raw ordered triple products. All real and complex
subfields below are generated over the prime field. -/

noncomputable section
namespace Sic4.SIC
variable (S : SIC)

def orientedField : Subfield ℂ :=
  Subfield.closure {z | ∃ a i j, S.triple a i j = z}

def realTripleField : Subfield ℝ :=
  Subfield.closure {x | ∃ a i j, (S.triple a i j).re = x}

def orientedMark (a : Label) : Subfield ℂ :=
  Subfield.closure {z | ∃ i j, S.triple a i j = z}

theorem mem_orientedField (a i j : Label) : S.triple a i j ∈ S.orientedField :=
  Subfield.subset_closure ⟨a,i,j,rfl⟩

theorem mem_realTripleField (a i j : Label) : (S.triple a i j).re ∈ S.realTripleField :=
  Subfield.subset_closure ⟨a,i,j,rfl⟩

theorem mem_orientedMark (a i j : Label) : S.triple a i j ∈ S.orientedMark a :=
  Subfield.subset_closure ⟨i,j,rfl⟩

theorem triple_reverse (a i j : Label) : star (S.triple a i j) = S.triple a j i := by
  have rev (x y : Vec) : star (overlap x y) = overlap y x := by
    rw [overlap, overlap, ← Matrix.star_dotProduct]
  simp only [triple, StarMul.star_mul, rev]
  ring

theorem nonreal_marked (a : Label) : ∃ i j, (S.triple a i j).im ≠ 0 := by
  by_contra! h
  have ha : S.antiPerm 1 := by
    apply (S.anti_iff_triple 1 a).mpr
    intro i j
    rw [Complex.star_def, Complex.conj_eq_iff_im.mpr (h i j)]
    rfl
  exact S.anti_disjoint 1 ha S.symmetryGroup.one_mem

theorem orientedMark_eq (a : Label) : S.orientedMark a = S.orientedField := by
  apply le_antisymm
  · apply Subfield.closure_le.mpr
    rintro z ⟨i,j,rfl⟩
    exact S.mem_orientedField _ _ _
  · apply Subfield.closure_le.mpr
    rintro z ⟨i,j,k,rfl⟩
    have ne (b : Label) : S.triple a b b ≠ 0 := by
      unfold triple
      exact mul_ne_zero (mul_ne_zero (S.overlap_nonzero _ _) (S.overlap_nonzero _ _))
        (S.overlap_nonzero _ _)
    have m := S.mem_orientedMark a
    have e : S.triple i j k = (S.triple a i j * S.triple a j k * S.triple a k i) /
        (S.triple a i i * S.triple a j j * S.triple a k k) := by
      apply (eq_div_iff (mul_ne_zero (mul_ne_zero (ne _) (ne _)) (ne _))).mpr
      simp only [triple, S.unit]
      ring
    rw [e]
    exact div_mem (mul_mem (mul_mem (m _ _) (m _ _)) (m _ _))
      (mul_mem (mul_mem (m _ _) (m _ _)) (m _ _))

theorem realTripleField_le : S.realTripleField ≤ S.orientedField.comap Complex.ofRealHom := by
  apply Subfield.closure_le.mpr
  rintro x ⟨a,i,j,rfl⟩
  change ((S.triple a i j).re : ℂ) ∈ S.orientedField
  have h : ((S.triple a i j).re : ℂ) = (S.triple a i j + S.triple a j i)/2 := by
    rw [← S.triple_reverse a i j, Complex.star_def, Complex.add_conj]
    push_cast
    ring
  rw [h]
  exact div_mem (add_mem (S.mem_orientedField _ _ _) (S.mem_orientedField _ _ _))
    (by simp)

theorem real_coordinates_of_generators (F : Subfield ℝ) (s : Set ℂ)
    (w : ℝ) (wn : w ≠ 0) (ws : w*w ∈ F)
    (h : ∀ z ∈ s, z.re ∈ F ∧ z.im * w ∈ F)
    (z : ℂ) (hz : z ∈ Subfield.closure s) : z.re ∈ F ∧ z.im * w ∈ F := by
  have prod (u v : ℝ) (hu : u*w ∈ F) (hv : v*w ∈ F) : u*v ∈ F := by
    have e : u*v = u*w*(v*w)/(w*w) :=
      (eq_div_iff (mul_ne_zero wn wn)).mpr (by ring)
    rw [e]
    exact div_mem (mul_mem hu hv) ws
  refine Subfield.closure_induction (p := fun y _ => y.re ∈ F ∧ y.im * w ∈ F)
    h ?_ ?_ ?_ ?_ ?_ hz
  · simp
  · rintro x y _ _ ⟨rx,ix⟩ ⟨ry,iy⟩
    rw [Complex.add_re,Complex.add_im,add_mul]
    exact ⟨add_mem rx ry,add_mem ix iy⟩
  · rintro x _ ⟨rx,ix⟩
    rw [Complex.neg_re,Complex.neg_im,neg_mul]
    exact ⟨neg_mem rx,neg_mem ix⟩
  · rintro x _ ⟨rx,ix⟩
    have n : Complex.normSq x ∈ F := add_mem (mul_mem rx rx) (prod _ _ ix ix)
    rw [Complex.inv_re,Complex.inv_im,div_mul_eq_mul_div,neg_mul]
    exact ⟨div_mem rx n,div_mem (neg_mem ix) n⟩
  · rintro x y _ _ ⟨rx,ix⟩ ⟨ry,iy⟩
    rw [Complex.mul_re,Complex.mul_im,add_mul,mul_assoc,mul_right_comm x.im y.re]
    exact ⟨sub_mem (mul_mem rx ry) (prod _ _ ix iy),
      add_mem (mul_mem rx iy) (mul_mem ix ry)⟩

end Sic4.SIC

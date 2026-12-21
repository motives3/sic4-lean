import Sic4.FlipBase

/-! One pair of oppositely oriented squared triples of the Walsh array
recovers both its real amplitude and the imaginary unit. -/

namespace Sic4.SIC
open Walsh Complex

private theorem scalar_formula :
    ((normalizer ^ 2 : ℝ) : ℂ) = (7 - (amplitude : ℂ) ^ 2) / 20 := by
  have h : normalizer ^ 2 = (7 - amplitude ^ 2) / 20 := by
    linear_combination (normalizer ^ 2 * amplitude_poly +
      (7 - amplitude ^ 2) * normalizer_eq) / 20
  rw [h]
  push_cast
  rfl

/-- In the reference gauge the overlaps 49 and 09 coincide. -/
private theorem reference_triple :
    standard.triple 0 4 9 = (7 - (amplitude : ℂ) ^ 2) / 100 *
      ((amplitude : ℂ) + 1 + I * ((amplitude : ℂ) - 1)) := by
  have gram (k l : Label) : overlap (standard.v k) (standard.v l) =
      ((normalizer ^ 2 : ℝ) : ℂ) * overlap (raw amplitude (decode k)) (raw amplitude (decode l)) :=
    scale_overlap _ _ _
  have eq : overlap (standard.v 4) (standard.v 9) = overlap (standard.v 0) (standard.v 9) := by
    rw [gram, gram]
    congr 1
    change overlap (raw amplitude (1,0,0)) (raw amplitude (2,0,1)) =
      overlap (raw amplitude (0,0,0)) (raw amplitude (2,0,1))
    simp [raw, masked, seed, sgn, overlap, dotProduct, Fin.sum_univ_four]
    ring
  have val : overlap (raw amplitude (decode 0)) (raw amplitude (decode 4)) =
      (amplitude : ℂ) + 1 + I * ((amplitude : ℂ) - 1) := by
    change overlap (raw amplitude (0,0,0)) (raw amplitude (1,0,0)) = _
    simp [raw, masked, seed, sgn, overlap, dotProduct, Fin.sum_univ_four]
    ring
  rw [triple, eq, mul_assoc, standard.overlap_reciprocal, if_neg (by decide : (0 : Label) ≠ 9),
    gram, scalar_formula, val]
  ring

private theorem reference_sum :
    125 * (standard.triple 0 4 9 ^ 2 + standard.triple 0 9 4 ^ 2) =
      (amplitude : ℂ) * (5 - (amplitude : ℂ) ^ 2) := by
  have p : ((amplitude : ℂ) ^ 2 - 2) ^ 2 = 5 := by exact_mod_cast amplitude_poly
  rw [← standard.triple_reverse 0 4 9, reference_triple]
  simp only [Complex.star_def, map_mul, map_add, map_sub, map_pow, map_div₀,
    map_ofNat, map_one, conj_I, conj_ofReal]
  linear_combination (amplitude : ℂ) / 10 * p +
    ((7 - (amplitude : ℂ)^2)^2 * ((amplitude : ℂ) - 1)^2 / 40) * I_sq

private theorem reference_difference :
    125 * (standard.triple 0 4 9 ^ 2 - standard.triple 0 9 4 ^ 2) =
      I * ((amplitude : ℂ) ^ 2 - 3) := by
  have p : ((amplitude : ℂ) ^ 2 - 2) ^ 2 = 5 := by exact_mod_cast amplitude_poly
  rw [← standard.triple_reverse 0 4 9, reference_triple]
  simp only [Complex.star_def, map_mul, map_add, map_sub, map_pow, map_div₀,
    map_ofNat, map_one, conj_I, conj_ofReal]
  linear_combination (I * ((amplitude : ℂ)^2 - 11) / 20) * p

/-- The two directions on this one triangle generate the coordinates
needed for all Gram products, including the square of the normalizer. -/
theorem reference_generators (F : Subfield ℂ) (u : standard.triple 0 4 9 ^ 2 ∈ F)
    (v : standard.triple 0 9 4 ^ 2 ∈ F) : (amplitude : ℂ) ∈ F ∧ I ∈ F := by
  let x := (amplitude : ℂ)
  have p : (x ^ 2 - 2) ^ 2 = 5 := by unfold x; exact_mod_cast amplitude_poly
  have r : x * (5 - x ^ 2) ∈ F := reference_sum ▸ F.mul_mem (ofNat_mem F 125) (F.add_mem u v)
  have d : I * (x ^ 2 - 3) ∈ F :=
    reference_difference ▸ F.mul_mem (ofNat_mem F 125) (F.sub_mem u v)
  have q : x ^ 2 ∈ F := by
    have eq : ((I * (x ^ 2 - 3)) ^ 2 + 10) / 2 = x ^ 2 := by
      rw [mul_pow, I_sq]
      linear_combination -p / 2
    exact eq ▸ F.div_mem (F.add_mem (F.pow_mem d 2) (ofNat_mem F 10)) (ofNat_mem F 2)
  have a : 5 - x ^ 2 ≠ 0 := by
    intro e
    rw [← sub_eq_zero.mp e] at p
    norm_num at p
  have b : x ^ 2 - 3 ≠ 0 := by
    intro e
    rw [sub_eq_zero.mp e] at p
    norm_num at p
  constructor
  · have h := F.div_mem r (F.sub_mem (ofNat_mem F 5) q)
    rw [mul_div_cancel_right₀ _ a] at h
    exact h
  · have h := F.div_mem d (F.sub_mem q (ofNat_mem F 3))
    rw [mul_div_cancel_right₀ _ b] at h
    exact h

private theorem reference_overlap_mem (F : Subfield ℂ) (hx : (amplitude : ℂ) ∈ F)
    (hi : I ∈ F) (i j : Label) : overlap (standard.v i) (standard.v j) ∈ F := by
  have realSign (u) : (sgn u : ℂ) ∈ F := by
    rw [sgn]
    split
    · rw [ofReal_one]; exact F.one_mem
    · rw [ofReal_neg, ofReal_one]; exact F.neg_mem F.one_mem
  have coords (k l : Fin 4) :
      seed amplitude k l ∈ F ∧ star (seed amplitude k l) ∈ F := by
    fin_cases k <;> fin_cases l <;>
      simp [seed, hx, hi, F.one_mem, F.neg_mem hi, F.neg_mem F.one_mem]
  have scalar : ((normalizer ^ 2 : ℝ) : ℂ) ∈ F := by
    rw [scalar_formula]
    exact F.div_mem (F.sub_mem (ofNat_mem F 7) (F.pow_mem hx 2)) (ofNat_mem F 20)
  change overlap ((normalizer : ℂ) • raw amplitude (decode i))
    ((normalizer : ℂ) • raw amplitude (decode j)) ∈ F
  rw [scale_overlap, raw, raw, masked_overlap, walsh]
  push_cast
  apply F.mul_mem (by simpa only [ofReal_pow] using scalar)
  refine F.add_mem (F.add_mem (F.add_mem ?_ ?_) ?_) ?_
  · exact F.mul_mem (coords _ _).2 (coords _ _).1
  · exact F.mul_mem (F.mul_mem (F.mul_mem (realSign _) (realSign _))
      (coords _ _).2) (coords _ _).1
  · exact F.mul_mem (F.mul_mem (F.mul_mem (realSign _) (realSign _))
      (coords _ _).2) (coords _ _).1
  · exact F.mul_mem (F.mul_mem (F.mul_mem (F.mul_mem (realSign _) (realSign _))
      (F.mul_mem (realSign _) (realSign _))) (coords _ _).2) (coords _ _).1

/-- In the reference class two opposite orientations of a single triangle
already suffice after squaring. -/
theorem reference_field_of_pair (F : Subfield ℂ) (u : standard.triple 0 4 9 ^ 2 ∈ F)
    (v : standard.triple 0 9 4 ^ 2 ∈ F) : standard.orientedField ≤ F := by
  obtain ⟨hx, hi⟩ := reference_generators F u v
  have h := reference_overlap_mem F hx hi
  apply Subfield.closure_le.mpr
  rintro _ ⟨i, j, k, rfl⟩
  exact F.mul_mem (F.mul_mem (h i j) (h j k)) (h k i)

/-- The reverse square is a rational multiple of the reciprocal, so one
squared raw triple generates the entire oriented field of the reference. -/
theorem reference_field_of_square (F : Subfield ℂ) (u : standard.triple 0 4 9 ^ 2 ∈ F) :
    standard.orientedField ≤ F := by
  have pair : standard.triple 0 4 9 * standard.triple 0 9 4 = 1/125 := by
    rw [← standard.triple_reverse 0 4 9, Complex.star_def, mul_conj, triple]
    rw [map_mul, map_mul, standard.angle 0 4 (by decide), standard.angle 4 9 (by decide),
      standard.angle 9 0 (by decide)]
    norm_num
  apply reference_field_of_pair F u
  have v : (standard.triple 0 4 9 * standard.triple 0 9 4) ^ 2 ∈ F := by
    rw [pair]
    exact F.pow_mem (F.div_mem F.one_mem (ofNat_mem F 125)) 2
  rw [mul_pow] at v
  have h := F.div_mem v u
  rwa [mul_div_cancel_left₀ _ (pow_ne_zero 2 (standard.triple_nz 0 4 9))] at h

variable (S : SIC)

/-- The marked square field of every unitary copy of the reference array
equals its full oriented triple field, for every choice of mark. -/
theorem standard_squares (std : S.IsStandard) (a : Label) :
    S.squaredMark a = S.orientedField := by
  obtain ⟨σ, eq⟩ := std
  have raw (i j k) : S.triple i j k = standard.triple (σ i) (σ j) (σ k) :=
    (S.equivalentVia_iff_triple standard σ i).mp eq j k
  have square (i j k) : standard.triple i j k ^ 2 ∈ S.squaredMark a := by
    have h := S.triple_square_mem a (σ.symm i) (σ.symm j) (σ.symm k)
    rwa [raw, σ.apply_symm_apply, σ.apply_symm_apply, σ.apply_symm_apply] at h
  have incl := reference_field_of_square _ (square 0 4 9)
  apply le_antisymm (S.squaredMark_le a)
  apply Subfield.closure_le.mpr
  rintro _ ⟨i, j, k, rfl⟩
  rw [raw]
  exact incl (standard.mem_orientedField _ _ _)

end Sic4.SIC

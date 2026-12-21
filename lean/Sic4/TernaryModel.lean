import Sic4.TernaryModelData
import Sic4.TernaryPhysical

/-! Reduction of the sixteen labelled standard lines, with the two
square roots and the dual sign tracked at a single place. -/

noncomputable section
namespace Sic4.Walsh
open Matrix IsLocalRing FourierTail Complex
open scoped Matrix

theorem modelGram_neg {F : Type} [Field F] (t i : F) (x y : Label) :
    modelGram t (-i) x y = modelGram t i y x := by
  simp only [modelGram, of_apply, neg_neg, dotProduct_comm (modelRay t i x)]

private theorem modelRay_complex (t : ℝ) (u : Label) :
    modelRay (t : ℂ) I u = raw t (decode u) := by
  have sign (b : Fin 2) : modelSign ℂ b = (sgn b : ℂ) := by fin_cases b <;> simp [modelSign, sgn]
  rw [modelRay, raw, masked]
  simp only [modelSeed, seed, sign, ofReal_mul]

private theorem modelRay_dual (t : ℝ) (u : Label) :
    modelRay (t : ℂ) (-I) u = star (raw t (decode u)) := by
  have h (a k : Fin 4) : modelSeed (t : ℂ) (-I) a k = star (seed t a k) := by
    fin_cases a <;> fin_cases k <;> simp [modelSeed, seed, Complex.star_def]
  have sign (b : Fin 2) : modelSign ℂ b = (sgn b : ℂ) := by fin_cases b <;> simp [modelSign, sgn]
  funext k
  fin_cases k <;> simp [modelRay, raw, masked, h, sign, Complex.star_def]

theorem standard_gram (u v : Label) :
    overlap (standard.v u) (standard.v v) = modelGram (amplitude : ℂ) I u v := by
  change overlap ((normalizer : ℂ) • raw amplitude (decode u))
    ((normalizer : ℂ) • raw amplitude (decode v)) = _
  rw [scale_overlap, modelGram, of_apply, modelRay_complex, modelRay_dual]
  have n : ((normalizer ^ 2 : ℝ) : ℂ) * ((amplitude : ℂ)^2 + 3) = 1 := by
    exact_mod_cast normalizer_eq
  have nz : (amplitude : ℂ)^2 + 3 ≠ 0 := right_ne_zero_of_mul (by rw [n]; exact one_ne_zero)
  rw [eq_div_iff nz, mul_right_comm, n, one_mul, overlap]

variable {V : ValuationSubring ℂ}

private theorem redNeg {x : ℂ} {a : ResidueField V}
    (h : Reduces V x a) : Reduces V (-x) (-a) := by
  obtain ⟨y,rfl,rfl⟩ := h
  exact ⟨-y,rfl,map_neg _ _⟩

private theorem redSeed {t z : ℂ} {a b : ResidueField V}
    (ht : Reduces V t a) (hz : Reduces V z b) (p k : Fin 4) :
    Reduces V (modelSeed t z p k) (modelSeed a b p k) := by
  have r : Reduces V 1 1 := ⟨1,rfl,map_one _⟩
  fin_cases p <;> fin_cases k <;> first | exact ht | exact hz | exact redNeg hz | exact r | exact redNeg r

private theorem redRay {t z : ℂ} {a b : ResidueField V}
    (ht : Reduces V t a) (hz : Reduces V z b) (u : Label) (k : Fin 4) :
    Reduces V (modelRay t z u k) (modelRay a b u k) := by
  have sign (p : Fin 2) : Reduces V (modelSign ℂ p) (modelSign (ResidueField V) p) := by
    have r : Reduces V 1 1 := ⟨1,rfl,map_one _⟩
    unfold modelSign
    split
    · exact r
    · exact redNeg r
  have s := redSeed ht hz (decode u).1
  have r := sign (decode u).2.1
  have w := sign (decode u).2.2
  fin_cases k
  · exact s 0
  · exact r.mul (s 1)
  · exact w.mul (s 2)
  · exact (r.mul w).mul (s 3)

theorem reduce_modelGram {t z : ℂ} {a b : ResidueField V}
    (ht : Reduces V t a) (hz : Reduces V z b) (hn : a^2 + 3 ≠ 0) (u v : Label) :
    Reduces V (modelGram t z u v) (modelGram a b u v) := by
  have hd : Reduces V 3 3 := by simpa using reduces_nat V 3
  exact (reduces_sum (fun k => (redRay ht (redNeg hz) u k).mul (redRay ht hz v k))).div
    (ht.sq.add hd) hn

private theorem redSqrt {z : ℂ} {y : ResidueField V}
    (r : Reduces V (z^2) y) : ∃ t, Reduces V z t ∧ t^2 = y := by
  have m : z ∈ V := by
    rcases eq_or_ne z 0 with h|h
    · exact h.symm ▸ V.zero_mem
    rcases V.mem_or_inv_mem z with j|j
    · exact j
    have k := V.mul_mem _ _ r.mem j
    rwa [sq,mul_inv_cancel_right₀ h] at k
  obtain ⟨t,ht⟩ := red_of_mem m
  exact ⟨t,ht,ht.sq.unique r⟩

variable (V) [CharP (ResidueField V) 3]

theorem model_parameters_three :
    ∃ t i : ResidueField V,
      Reduces V (amplitude : ℂ) t ∧ Reduces V I i ∧ i^2 = -1 ∧
      Reduces V (Real.sqrt 5 : ℂ) (t^2 - 2) ∧ (t^2 - 2)^2 = -1 ∧ t^2+3 ≠ 0 := by
  obtain ⟨j,hj,h⟩ := SIC.sqrt_five_three V
  have ht : Reduces V 2 2 := by simpa using reduces_nat V 2
  have h1 : Reduces V 1 1 := ⟨1,rfl,map_one _⟩
  have he : (amplitude : ℂ)^2 = 2 + (Real.sqrt 5 : ℂ) := by exact_mod_cast amplitude_eq
  obtain ⟨t,tred,tsq⟩ := redSqrt (show Reduces V ((amplitude : ℂ)^2) (2+j) from
    he.symm ▸ ht.add hj)
  obtain ⟨i,ired,isq⟩ := redSqrt (show Reduces V (I^2) (-1) from I_sq.symm ▸ redNeg h1)
  refine ⟨t,i,tred,ired,isq,?_,?_,?_⟩
  · rwa [tsq,add_sub_cancel_left]
  · rwa [tsq,add_sub_cancel_left]
  · intro hn
    have h3 : (3 : ResidueField V) = 0 := by simpa using CharP.cast_eq_zero (ResidueField V) 3
    have eq : j = 1 := by linear_combination hn - tsq - 2 * h3
    rw [eq,one_pow] at h
    have z : (1 : ResidueField V) = 0 := by linear_combination h3 - h
    exact one_ne_zero z

theorem modelGram_nonzero {t i : ResidueField V}
    (h : ∀ u v, Reduces V (overlap (standard.v u) (standard.v v)) (modelGram t i u v))
    (u v : Label) : modelGram t i u v ≠ 0 := by
  have hh := (h u v).mul (h v u)
  rw [standard.overlap_reciprocal] at hh
  have h1 : Reduces V 1 1 := ⟨1,rfl,map_one _⟩
  apply left_ne_zero_of_mul (b := modelGram t i v u)
  by_cases e : u = v
  · rw [if_pos e] at hh
    rw [hh.unique h1]
    exact one_ne_zero
  have h5 : Reduces V 5 5 := by simpa using reduces_nat V 5
  have nz : (5 : ResidueField V) ≠ 0 := (PoleReduction.Ground.five (V := V) ⟨.inr inferInstance⟩).out
  rw [if_neg e] at hh
  rw [hh.unique (h1.div h5 nz)]
  exact div_ne_zero one_ne_zero nz

/-- The two signs are determined by the same place. In particular
nothing here identifies the reductions of I and √5. -/
theorem standard_three :
    ∃ t i : ResidueField V, i^2 = -1 ∧ (t^2 - 2)^2 = -1 ∧
      (∀ u v, Reduces V (overlap (standard.v u) (standard.v v)) (modelGram t i u v)) ∧
      ∀ a u v, Reduces V (standard.chartGram a u v) (modelChart t i a u v) := by
  obtain ⟨t,i,tr,ir,isq,_,tsq,hn⟩ := model_parameters_three V
  have h (u v : Label) : Reduces V (overlap (standard.v u) (standard.v v)) (modelGram t i u v) := by
    rw [standard_gram]
    exact reduce_modelGram tr ir hn u v
  refine ⟨t,i,isq,tsq,h,fun a u v => ?_⟩
  exact ((h a u).mul (h u v)).div (h a v) (modelGram_nonzero V h a v)

end Sic4.Walsh

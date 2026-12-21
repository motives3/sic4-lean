import Sic4.TernaryGrid

/-! The four roots for the amplitude form one Frobenius orbit.
Changing the other square root transposes the raw matrix. -/
noncomputable section
namespace Sic4.Walsh
open Matrix IsLocalRing SIC

variable {F : Type} [Field F]

private theorem map_seed (f : F →+* F) (t j : F) (u k : Fin 4) :
    f (modelSeed t j u k) = modelSeed (f t) (f j) u k := by
  fin_cases u <;> fin_cases k <;> simp [modelSeed]

private theorem map_ray (f : F →+* F) (t j : F) (u : Label) (k : Fin 4) :
    f (modelRay t j u k) = modelRay (f t) (f j) u k := by
  have sign (x : Fin 2) : f (modelSign F x) = modelSign F x := by
    unfold modelSign
    split <;> simp
  fin_cases k <;> simp [modelRay,sign,map_seed]

private theorem map_model (f : F →+* F) (t j : F) (u v : Label) :
    f (modelGram t j u v) = modelGram (f t) (f j) u v := by
  simp only [modelGram,of_apply,dotProduct,map_div₀,map_sum,map_mul,map_ray,map_neg,
    map_add,map_pow,map_ofNat]

theorem map_path (f : F →+* F) (t j : F) (u v w : Label) :
    f (pathRatio (modelGram t j) u v w) = pathRatio (modelGram (f t) (f j)) u v w := by
  rw [pathRatio,pathRatio,map_div₀,map_mul,map_model,map_model,map_model]

variable [CharP F 3]

theorem neg_ninth {x : F} (h : (x^2-2)^2 = -1) : x^9 = -x := by
  have three := Cert.three_zero F
  have j := Cert.quartic h (show x^2 = 2+(x^2-2) by ring)
  have e : x^8 = -1 := by
    rw [show (8:ℕ) = 4*2 by rfl,pow_mul,j]
    linear_combination j + (x^2+1)*three
  rw [pow_succ,e,neg_one_mul]

private theorem amplitude_orbit {x t : F}
    (hx : (x^2-2)^2 = -1) (ht : (t^2-2)^2 = -1) :
    ∃ f : F →+* F, f x = t := by
  have aux {a : F} (ha : (a^2-2)^2 = -1) (f : F →+* F) (fa : f x = a)
      (e : t^2-2 = a^2-2) : ∃ g : F →+* F, g x = t := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (sub_left_inj.mp e) with ht'|ht'
    · exact ⟨f,fa.trans ht'.symm⟩
    · refine ⟨(iterateFrobenius F 3 2).comp f,?_⟩
      rw [RingHom.comp_apply,fa,iterateFrobenius_def,ht']
      exact neg_ninth ha
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (ht.trans hx.symm) with h|h
  · exact aux hx (RingHom.id _) rfl h
  · let f := frobenius F 3
    have e : (f x)^2-2 = -(x^2-2) := by
      calc
        _ = f (x^2-2) := by rw [map_sub,map_pow,map_ofNat]
        _ = -(x^2-2) := by rw [show f (x^2-2) = (x^2-2)^3 by rfl,pow_succ,hx,neg_one_mul]
    exact aux (by rw [e,neg_sq,hx]) f rfl (h.trans e.symm)

theorem all_reference_models (V : ValuationSubring ℂ) [CharP (ResidueField V) 3]
    {t j : ResidueField V} (hj : j^2 = -1) (ht : (t^2 - 2)^2 = -1) :
    Grid (modelGram t j) ∧ PathRigid (modelGram t j) ∧ ∀ x y, modelGram t j x y ≠ 0 := by
  obtain ⟨b,i,hi,hb,raw,chart⟩ := standard_three V
  obtain ⟨g,w⟩ := reference_grid chart
  obtain ⟨f,rfl⟩ := amplitude_orbit hb ht
  have g' : Grid (modelGram (f b) (f i)) := by
    intro x u v
    simpa only [map_path] using congrArg f (g x u v)
  have w' (x y) : ∑ z, pathRatio (modelGram (f b) (f i)) x z y = 1 := by
    simpa only [map_sum,map_path,map_one] using congrArg f (w x y)
  have nz (x y) : modelGram (f b) (f i) x y ≠ 0 := by
    rw [← map_model]
    exact (map_ne_zero f).mpr (modelGram_nonzero V raw x y)
  have ij : j^2 = (f i)^2 := by rw [← map_pow,hi,map_neg,map_one,hj]
  have r := model_rigid (ij.symm.trans hj) ht g' w'
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp ij with rfl|rfl
  · exact ⟨g',r,nz⟩
  · rw [show modelGram (f b) (-f i) = (modelGram (f b) (f i))ᵀ from
        Matrix.ext (modelGram_neg _ _)]
    exact ⟨g'.transpose,r.transpose,fun x y => nz y x⟩

end Sic4.Walsh

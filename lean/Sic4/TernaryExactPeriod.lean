import Sic4.TernaryReferenceFiber
import Sic4.TernaryUniversal

/-! The exact Frobenius period with the reference labels fixed. -/
noncomputable section
namespace Sic4.SIC
open IsLocalRing Walsh Matrix

variable {F : Type} [Field F] [CharP F 3] {t j : F}

private theorem positive_witness (hj : j^2 = -1) (ht : t^2 = 2+j) :
    ∃ x z y, pathRatio (modelGram t j) x z y = t + t^2 := by
  refine ⟨0,weylLabel (2,1),weylLabel (0,1),?_⟩
  change modelChart t j 0 _ _ = _
  rw [← Cert.chart_eval hj ht, show Cert.codeC (2,1) (0,1) = 12 by decide +kernel]
  norm_num [Cert.eval,Cert.d0,Cert.d1,Cert.d2,Cert.d3]

private theorem model_witness (hj : j^2 = -1) (ht : (t^2-2)^2 = -1) :
    ∃ x z y, pathRatio (modelGram t j) x z y = t + t^2 := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (ht.trans hj.symm) with e|e
  · exact positive_witness hj (by linear_combination e)
  · obtain ⟨x,z,y,p⟩ := positive_witness (by rw [neg_sq,hj] : (-j)^2 = -1)
      (by linear_combination e : t^2 = 2+(-j))
    have tr : modelGram t (-j) = (modelGram t j)ᵀ := Matrix.ext (modelGram_neg t j)
    rw [tr,pathRatio_transpose] at p
    exact ⟨y,z,x,p⟩

private theorem ninth_moves (ht : (t^2-2)^2 = -1) :
    iterateFrobenius F 3 2 (t + t^2) ≠ t + t^2 := by
  have neg : iterateFrobenius F 3 2 t = -t := neg_ninth ht
  intro eq
  rw [map_add,map_pow,neg,neg_sq] at eq
  have zero : t = 0 := by linear_combination eq + t * Cert.three_zero F
  have quartic := Cert.quartic ht (show t^2 = 2+(t^2-2) by ring)
  rw [zero] at quartic
  norm_num at quartic

private theorem fourth_fixes (hj : j^2 = -1) (ht : (t^2-2)^2 = -1) (x z y : Label) :
    iterateFrobenius F 3 4 (pathRatio (modelGram t j) x z y) =
      pathRatio (modelGram t j) x z y := by
  have neg : iterateFrobenius F 3 2 t = -t := neg_ninth ht
  have fix : iterateFrobenius F 3 2 j = j := by
    change j ^ 9 = j
    rw [pow_succ, show (8 : ℕ) = 2*4 by rfl, pow_mul, hj]
    norm_num
  rw [show (4 : ℕ) = 2+2 by rfl, iterateFrobenius_add_apply, map_path, map_path,
    neg, map_neg, neg, neg_neg, fix, fix]

variable {V : ValuationSubring ℂ} [CharP (ResidueField V) 3] {a : Label}
    {B : Matrix Label Label (ResidueField V)}

/-- At any mark one ordered path has value outside the nine-element subfield. -/
theorem reference_path_moved (m : ReferenceChart a B) :
    ∃ x z y, (pathRatio B x z y)^9 ≠ pathRatio B x z y := by
  obtain ⟨t,j,e,hj,ht,eq⟩ := m
  obtain ⟨_,_,nz⟩ := all_reference_models V hj ht
  obtain ⟨x,z,y,p⟩ := model_witness hj ht
  refine ⟨e.symm x, e.symm z, e.symm y, ?_⟩
  rw [reference_ratio nz eq, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
    Equiv.apply_symm_apply, p]
  exact ninth_moves ht

/-- This period fixes every entry, without a permutation of labels. -/
theorem reference_period (m : ReferenceChart a B) (n : ℕ) :
    (∀ x y, (B x y)^(3^n : ℕ) = B x y) ↔ 4 ∣ n := by
  let P (k : ℕ) := ∀ x y, iterateFrobenius (ResidueField V) 3 k (B x y) = B x y
  change P n ↔ _
  have step (k l : ℕ) (hl : P l) : P (k+l) ↔ P k := by
    simp only [P,iterateFrobenius_add_apply,hl]
  have four : P 4 := by
    obtain ⟨t,j,e,hj,ht,eq⟩ := m
    intro x y
    rw [eq]
    exact fourth_fixes hj ht _ _ _
  have mult (k : ℕ) : P (4*k) := by
    induction k with
    | zero => intro x y; simp
    | succ k ih => rw [Nat.mul_succ,step _ _ four]; exact ih
  constructor
  · intro hn
    by_contra h
    obtain ⟨x,z,y,p⟩ := reference_path_moved m
    have two : P 2 := by
      have split : n = 2+4*(n/4) ∨ n+n = 2+4*((n+n)/4) := by omega
      rcases split with he|he
      · exact (step 2 _ (mult (n/4))).mp (he ▸ hn)
      · have dbl := (step n n hn).mpr hn
        rw [he] at dbl
        exact (step 2 _ (mult _)).mp dbl
    apply p
    change iterateFrobenius (ResidueField V) 3 2 (pathRatio B x z y) = _
    rw [pathRatio,map_div₀,map_mul,two,two,two]
  · rintro ⟨k,rfl⟩
    exact mult k

/-- A common Frobenius period on all ternary charts must be a multiple of four. -/
theorem four_dvd_uniform_period (n : ℕ)
    (fix : ∀ (F : Type) [Field F] [CharP F 3] (a : Label),
      ∀ G ∈ ternaryChart F a, ∀ i j, (G i j) ^ (3 ^ n : ℕ) = G i j) : 4 ∣ n := by
  obtain ⟨V,h3,all⟩ := common_place_three
  letI := h3
  obtain ⟨A,hA,_,red⟩ := all standard 0
  obtain ⟨t,j,hj,ht,_,charts⟩ := standard_three V
  have m : ReferenceChart 0 A :=
    ⟨t,j,1,hj,ht,fun x y => (red x y).1.unique (charts 0 x y)⟩
  exact (reference_period m n).mp (fix _ 0 A hA)

end Sic4.SIC

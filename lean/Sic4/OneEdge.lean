import Sic4.RawPhaseField
import Sic4.SignSingle
import Sic4.FlipRigidity

/-! A single marked edge suffices for sign recovery. -/
noncomputable section
namespace Sic4.SIC
open Matrix
variable {S : SIC}

theorem FullSpark4.dephase (fs : S.FullSpark4) (a : Label) : (S.dephaseAt a).FullSpark4 := by
  intro p inj
  let z (i : Fin 4) := if p i = a then 1 else (Real.sqrt 5 : ℂ) * overlap (S.v (p i)) (S.v a)
  have nz (i) : z i ≠ 0 := by
    unfold z
    split
    · exact one_ne_zero
    · exact mul_ne_zero (by norm_num) (S.overlap_nonzero _ _)
  let u := fun i => Units.mk0 (z i) (nz i)
  exact (fs p inj).units_smul u

/-- Agreement on one oriented edge list, together with all squared
triples at one endpoint, implies equivalence with every label fixed. -/
theorem one_row (S : SIC) (T : SIC) {a b : Label} (ab : a ≠ b)
    (power : ∀ i j, T.triple a i j ^ 2 = S.triple a i j ^ 2)
    (row : ∀ j, T.triple a b j = S.triple a b j) : S.EquivalentVia T 1 := by
  let G := (S.dephaseAt a).signGram
  let M := (T.dephaseAt a).signGram
  have formula (i j) : M i j = S.triangleRatio T a i j * G i j :=
    S.dephase_triangleRatio T a i j
  have eq (i j) (h : T.triple a i j = S.triple a i j) : G i j = M i j := by
    rw [formula,triangleRatio,h,div_self (S.triple_nz _ _ _),one_mul]
  have sg (i j) : M i j = G i j ∨ M i j = -G i j := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (power i j) with e|e
    · exact Or.inl (eq i j e).symm
    · right
      rw [formula,triangleRatio,e,neg_div,div_self (S.triple_nz _ _ _),neg_one_mul]
  have rows (j) : G a j = M a j ∧ G b j = M b j := by
    refine ⟨eq _ _ ?_,eq _ _ (row j)⟩
    simp only [triple,unit,one_mul,overlap_reciprocal]
  have hp : (S.dephaseAt a).SignPair M a b := ⟨ab,(T.dephaseAt a).signGram_rank,
    (T.dephaseAt a).unit,(T.dephaseAt a).signGram_pair,sg,rows⟩
  have same : G = M := hp.rigid
  apply (S.equivalentVia_iff_triple T 1 a).mpr
  intro i j
  have h : S.triangleRatio T a i j = 1 := by
    apply mul_right_cancel₀ (show G i j ≠ 0 from (S.dephaseAt a).overlap_nonzero i j)
    rw [← formula,one_mul,same]
  exact ((div_eq_one_iff_eq (S.triple_nz a i j)).mp h).symm

theorem one_good_edge (S : SIC) (T : SIC) {a b : Label}
    (ab : S.GoodEdge a b) (power : ∀ i j, T.triple a i j ^ 2 = S.triple a i j ^ 2) :
    S.EquivalentVia T 1 := by
  apply S.one_row T ab.1 power
  have signs (j) : T.trianglePhase a b j = S.trianglePhase a b j ∨
      T.trianglePhase a b j = -S.trianglePhase a b j := by
    have e := S.trianglePhase_ratio T a b j
    rw [triangleRatio] at e
    apply sq_eq_sq_iff_eq_or_eq_neg.mp
    apply (div_eq_one_iff_eq (pow_ne_zero 2 (S.trianglePhase_ne_zero a b j))).mp
    rw [← div_pow,e,div_pow,power,div_self (pow_ne_zero _ (S.triple_nz _ _ _))]
  intro j
  have eq := S.good_edge_equal ab (T.trianglePhase a b) (T.trianglePhase_right _ _)
    (T.trianglePhase_middle _ _) signs (T.phase_edge_sum ab.1) j
  have r := S.trianglePhase_ratio T a b j
  rw [eq,div_self (S.trianglePhase_ne_zero _ _ _),triangleRatio] at r
  exact (div_eq_one_iff_eq (S.triple_nz _ _ _)).mp r.symm

theorem raw_fixed_one (S : SIC) {a b : Label} (ab : a ≠ b)
    (σ : ℂ →+* ℂ) (sg : ∀ i j, σ (S.triple a i j) = S.triple a i j ∨
       σ (S.triple a i j) = -S.triple a i j)
    (row : ∀ j, σ (S.triple a b j) = S.triple a b j) :
    ∀ i j, σ (S.triple a i j) = S.triple a i j := by
  obtain ⟨T,rt,diag,pair,he⟩ := S.raw_phase_map a σ
  have u := S.triple_nz a
  have hp : (S.dephaseAt a).SignPair T a b := by
    refine ⟨ab,rt,diag,pair,?_,?_⟩
    · intro i j
      rw [he]
      rcases sg i j with e|e
      · exact Or.inl (by rw [e,div_self (u i j),one_mul])
      · exact Or.inr (by rw [e,neg_div,div_self (u i j),neg_one_mul])
    · intro j
      have e : σ (S.triple a a j) = S.triple a a j := by
        simp only [triple,unit,one_mul,overlap_reciprocal]
        split <;> simp [map_ofNat]
      rw [he,he,e,row,div_self (u a j),div_self (u b j),one_mul,one_mul]
      exact ⟨rfl,rfl⟩
  have all := hp.rigid
  intro i j
  apply (div_eq_one_iff_eq (u i j)).mp
  apply mul_right_cancel₀ (show (S.dephaseAt a).signGram i j ≠ 0 from
    (S.dephaseAt a).overlap_nonzero i j)
  rw [← he, one_mul, all]

/-- Every row suffices once the marked squares belong to the field. -/
theorem oriented_of_row (S : SIC) {a b : Label} (ab : a ≠ b)
    (F : Subfield ℂ) (power : ∀ i j, S.triple a i j ^ 2 ∈ F)
    (row : ∀ j, S.triple a b j ∈ F) : S.orientedField ≤ F := by
  rw [← S.orientedMark_eq a,orientedMark]
  apply Subfield.closure_le.mpr
  rintro _ ⟨i,j,rfl⟩
  apply complex_descent F _
  · apply IsAlgebraic.of_pow (n := 2) (by decide)
    exact isAlgebraic_algebraMap (R := F) (A := ℂ) ⟨_,power i j⟩
  intro σ fix
  refine S.raw_fixed_one ab σ ?_ (fun k => fix _ (row k)) i j
  intro x y
  apply sq_eq_sq_iff_eq_or_eq_neg.mp
  rw [← map_pow,fix _ (power _ _)]

theorem squaredMark_eq_of_good (S : SIC) {a b : Label}
    (ab : S.GoodEdge a b) : S.squaredMark a = S.orientedField := by
  apply le_antisymm
  · apply Subfield.closure_le.mpr
    rintro _ ⟨i,j,rfl⟩
    exact pow_mem (S.mem_orientedField a i j) 2
  have pow (i j) : S.triple a i j ^ 2 ∈ S.squaredMark a :=
    Subfield.subset_closure ⟨i,j,rfl⟩
  apply S.oriented_of_row ab.1 _ pow
  intro j
  apply complex_descent (S.squaredMark a) _
  · apply IsAlgebraic.of_pow (n := 2) (by decide)
    exact isAlgebraic_algebraMap (R := S.squaredMark a) (A := ℂ) ⟨_,pow b j⟩
  intro σ fix
  apply S.raw_fixed_good ab σ _ j
  intro x
  apply sq_eq_sq_iff_eq_or_eq_neg.mp
  rw [← map_pow,fix _ (pow b x)]

theorem FullSpark4.one_row (_fs : S.FullSpark4) (T : SIC) {a b : Label} (ab : a ≠ b)
    (power : ∀ i j, T.triple a i j ^ 2 = S.triple a i j ^ 2)
    (row : ∀ j, T.triple a b j = S.triple a b j) : S.EquivalentVia T 1 :=
  S.one_row T ab power row

theorem FullSpark4.one_good_edge (_fs : S.FullSpark4) (T : SIC) {a b : Label}
    (ab : S.GoodEdge a b) (power : ∀ i j, T.triple a i j ^ 2 = S.triple a i j ^ 2) :
    S.EquivalentVia T 1 :=
  S.one_good_edge T ab power

theorem FullSpark4.raw_fixed_one (_fs : S.FullSpark4) {a b : Label} (ab : a ≠ b)
    (σ : ℂ →+* ℂ) (sg : ∀ i j, σ (S.triple a i j) = S.triple a i j ∨
       σ (S.triple a i j) = -S.triple a i j)
    (row : ∀ j, σ (S.triple a b j) = S.triple a b j) :
    ∀ i j, σ (S.triple a i j) = S.triple a i j :=
  S.raw_fixed_one ab σ sg row

theorem FullSpark4.oriented_of_row (_fs : S.FullSpark4) {a b : Label} (ab : a ≠ b)
    (F : Subfield ℂ) (power : ∀ i j, S.triple a i j ^ 2 ∈ F)
    (row : ∀ j, S.triple a b j ∈ F) : S.orientedField ≤ F :=
  S.oriented_of_row ab F power row

theorem FullSpark4.squaredMark_eq (_fs : S.FullSpark4) {a b : Label}
    (ab : S.GoodEdge a b) : S.squaredMark a = S.orientedField :=
  S.squaredMark_eq_of_good ab

end Sic4.SIC

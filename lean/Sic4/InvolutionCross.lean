import Sic4.InvolutionAction

/-! Squared overlaps of the normalized qubit components. -/

noncomputable section
namespace Sic4.SIC
open Matrix
open scoped Matrix

variable (S : SIC) {W : Mat} {σ : Equiv.Perm Label}

private theorem trace_sq_nonneg (A : Mat) :
    0 ≤ (Aᴴ * A).trace.re ∧ ((Aᴴ * A).trace.re = 0 → A = 0) := by
  have sq : (Aᴴ * A).trace.re = ∑ i, ∑ j, Complex.normSq (A j i) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, conjTranspose_apply,
      Complex.star_def, ← Complex.normSq_eq_conj_mul_self, ← Complex.coe_reAddGroupHom, map_sum]
    simp only [Complex.coe_reAddGroupHom, Complex.ofReal_re]
  rw [sq]
  have nn (i : Fin 4) : 0 ≤ ∑ j, Complex.normSq (A j i) :=
    Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
  refine ⟨Finset.sum_nonneg (fun i _ => nn i), ?_⟩
  intro hz
  ext i j
  have col := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => nn i)).mp hz j (Finset.mem_univ _)
  exact Complex.normSq_eq_zero.mp
    ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Complex.normSq_nonneg _)).mp col i
      (Finset.mem_univ _))

private theorem overlap_range {A B : Mat}
    (ah : Aᴴ = A) (bh : Bᴴ = B) (ai : A*A = A) (bi : B*B = B)
    (at1 : A.trace = 1) (bt1 : B.trace = 1) :
    0 ≤ (A*B).trace.re ∧ (A*B).trace.re ≤ 1 ∧
    ((A*B).trace.re = 1 → A = B) := by
  have low := (trace_sq_nonneg (A*B)).1
  rw [conjTranspose_mul, ah, bh, ← Matrix.mul_assoc, Matrix.mul_assoc B A A, ai,
    trace_mul_cycle, bi, trace_mul_comm B A] at low
  obtain ⟨hi, eq⟩ := trace_sq_nonneg (A-B)
  rw [conjTranspose_sub, ah, bh, sub_mul, mul_sub, mul_sub, ai, bi, trace_sub,
    trace_sub, trace_sub, at1, bt1, trace_mul_comm B A] at hi eq
  simp only [Complex.sub_re, Complex.one_re] at hi eq
  exact ⟨low, by linarith, fun h => sub_eq_zero.mp (eq (by linarith))⟩

private theorem compression_pair (E : Mat) (ee : E * E = E) (eh : Eᴴ = E)
    (p r : ℂ) (i j : Label) :
    (S.compressed E p i * S.compressed E r j).trace =
      p⁻¹ * r⁻¹ * (Complex.normSq (overlap (S.v i) (E *ᵥ S.v j)) : ℂ) := by
  have proj (k : Label) : E * S.P k * E = vecMulVec (E *ᵥ S.v k) (star (E *ᵥ S.v k)) := by
    rw [P, mul_vecMulVec, vecMulVec_mul, star_mulVec, eh]
  rw [compressed, compressed, smul_mul_assoc, mul_smul_comm, trace_smul,
    trace_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, proj, proj,
    vecMulVec_mul_vecMulVec, trace_vecMulVec, dotProduct_smul,
    smul_eq_mul, dotProduct_comm (E *ᵥ S.v i), star_dotProduct (E *ᵥ S.v j) (E *ᵥ S.v i),
    Complex.star_def, Complex.mul_conj, star_mulVec, eh, ← dotProduct_mulVec, mulVec_mulVec, ee]
  rfl

/-- Normalized squared overlap in plane δ for labels of classes ε and η. -/
def planeOverlap (W : Mat) (ε η δ : ℂ) (i j : Label) : ℂ :=
  let E := eigHalf W δ
  (S.compressed E (halfMass rootFive ε δ) i *
   S.compressed E (halfMass rootFive η δ) j).trace

theorem planeOverlap_component (d : S.InvolutionData W σ)
    (ε η δ : ℂ) (hd : δ^2 = 1) (i j : Label) :
    S.planeOverlap W ε η δ i j =
      (halfMass rootFive ε δ * halfMass rootFive η δ)⁻¹ *
        (Complex.normSq (S.component W δ i j) : ℂ) := by
  obtain ⟨eh, _, _, ee⟩ := d.planes δ hd
  rw [planeOverlap, S.compression_pair _ ee eh, mul_inv]
  rfl

theorem cross_complement (d : S.InvolutionData W σ)
    (ε : ℂ) (he : ε^2 = 1) {i j : Label}
    (hi : i ∈ S.pairReps W σ rootFive ε) (hj : j ∈ S.pairReps W σ rootFive (-ε)) :
    S.planeOverlap W ε (-ε) 1 i j + S.planeOverlap W ε (-ε) (-1) i j = 1 := by
  have hx := (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2
  have hy := (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).2
  have neq : ε ≠ -ε := by
    intro eq
    have hz : ε = 0 := by linear_combination eq / 2
    rw [hz] at he
    norm_num at he
  have diff : i ≠ j := by rintro rfl; exact neq (hx.symm.trans hy)
  have diff' : i ≠ σ j := by
    intro e
    rw [e, d.sameSign] at hx
    exact neq (hx.symm.trans hy)
  have mass (δ : ℂ) (hd : δ^2 = 1) :
      halfMass rootFive ε δ * halfMass rootFive (-ε) δ = 1/5 := by
    unfold halfMass
    linear_combination -(δ^2*rootFive^2/100)*he - rootFive^2/100*hd - sq_rootFive/100
  have norm := congrArg Complex.ofReal (d.cross i j diff diff').1
  rw [Complex.ofReal_add] at norm
  rw [S.planeOverlap_component d _ _ _ (by norm_num : (1:ℂ)^2 = 1),
    S.planeOverlap_component d _ _ _ (by norm_num : (-1:ℂ)^2 = 1),
    mass 1 (by norm_num), mass (-1) (by norm_num), ← mul_add, norm]
  norm_num


theorem planeOverlap_range (d : S.InvolutionData W σ)
    (ε η δ : ℂ) (he : ε^2 = 1) (hf : η^2 = 1) (hd : δ^2 = 1)
    {i j : Label} (hi : i ∈ S.pairReps W σ rootFive ε) (hj : j ∈ S.pairReps W σ rootFive η) :
    0 ≤ (S.planeOverlap W ε η δ i j).re ∧ (S.planeOverlap W ε η δ i j).re ≤ 1 ∧
    ((S.planeOverlap W ε η δ i j).re = 1 →
      S.compressed (eigHalf W δ) (halfMass rootFive ε δ) i =
        S.compressed (eigHalf W δ) (halfMass rootFive η δ) j) := by
  obtain ⟨_, at1, ah, ai⟩ := (d.quartets ε δ he hd).2.2.1 i hi
  obtain ⟨_, bt1, bh, bi⟩ := (d.quartets η δ hf hd).2.2.1 j hj
  exact overlap_range ah bh ai bi at1 bt1

private theorem weighted_overlap (d : S.InvolutionData W σ)
    (ε δ : ℂ) (he : ε^2 = 1) (hd : δ^2 = 1) (i j : Label) :
    (halfMass rootFive ε δ)^2 * S.planeOverlap W ε ε δ i j =
      (Complex.normSq (S.component W δ i j) : ℂ) := by
  have hn := (d.quartets ε δ he hd).2.1
  rw [S.planeOverlap_component d ε ε δ hd i j, ← sq, ← mul_assoc,
    mul_inv_cancel₀ (pow_ne_zero _ hn), one_mul]

/-- Every distinct pair of orbit representatives in a heavy quartet has
distinct and nonorthogonal compressed lines. -/
theorem heavy_overlap (d : S.InvolutionData W σ)
    (ε : ℂ) (he : ε^2 = 1) {i j : Label} (hij : i ≠ j)
    (hi : i ∈ S.pairReps W σ rootFive ε) (hj : j ∈ S.pairReps W σ rootFive ε) :
    0 < (S.planeOverlap W ε ε ε i j).re ∧ (S.planeOverlap W ε ε ε i j).re < 1 := by
  have diff : i ≠ σ j := by
    intro e
    have h := (Finset.mem_filter.mp hi).2
    rw [e, d.period] at h
    exact (lt_asymm h (Finset.mem_filter.mp hj).2)
  have he' : (-ε)^2 = 1 := by rw [neg_sq, he]
  have sum : Complex.normSq (S.component W ε i j) +
      Complex.normSq (S.component W (-ε) i j) = 1/5 := by
    have h := (d.cross i j hij diff).1
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (he.trans (one_pow 2).symm) with rfl | rfl
    · exact h
    · rw [neg_neg, add_comm]; exact h
  have eq := congrArg Complex.ofReal sum
  rw [Complex.ofReal_add, ← S.weighted_overlap d ε ε he he i j,
    ← S.weighted_overlap d ε (-ε) he he' i j] at eq
  have massH : (halfMass rootFive ε ε)^2 = ((3 + Real.sqrt 5 : ℝ) / 10 : ℝ) := by
    unfold halfMass
    rw [← sq, he]
    push_cast
    change _ = (3 + rootFive) / 10
    linear_combination sq_rootFive / 100
  have massL : (halfMass rootFive ε (-ε))^2 = ((3 - Real.sqrt 5 : ℝ) / 10 : ℝ) := by
    unfold halfMass
    rw [mul_neg, ← sq, he]
    push_cast
    change _ = (3 - rootFive) / 10
    linear_combination sq_rootFive / 100
  rw [massH, massL] at eq
  have r := congrArg Complex.re eq
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at r
  have hs : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h1 : 1 < Real.sqrt 5 := by nlinarith [Real.sqrt_nonneg 5]
  have h3 : Real.sqrt 5 < 3 := by nlinarith
  obtain ⟨lo, up, _⟩ := S.planeOverlap_range d ε ε (-ε) he he he' hi hj
  have pos : 0 < (3 + Real.sqrt 5)/10 := by linarith
  have pos' : 0 < (3 - Real.sqrt 5)/10 := by linarith
  constructor
  · apply pos_of_mul_pos_right _ pos.le
    linarith [mul_le_mul_of_nonneg_left up pos'.le]
  · apply lt_of_mul_lt_mul_left _ pos.le
    linarith [mul_nonneg pos'.le lo]


private theorem support_compressed {E : Mat} (ee : E * E = E) (p : ℂ) (i : Label) :
    E * S.compressed E p i = S.compressed E p i ∧
    S.compressed E p i * E = S.compressed E p i := by
  constructor
  · rw [compressed, mul_smul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ee]
  · rw [compressed, smul_mul_assoc, Matrix.mul_assoc _ E E, ee]

/-- Endpoints of the transition-probability interval correspond to equal
or complementary projections within the two-dimensional plane. -/
theorem planeOverlap_endpoint (d : S.InvolutionData W σ)
    (ε η δ : ℂ) (he : ε^2 = 1) (hf : η^2 = 1) (hd : δ^2 = 1)
    {i j : Label} (hi : i ∈ S.pairReps W σ rootFive ε) (hj : j ∈ S.pairReps W σ rootFive η)
    (h : S.planeOverlap W ε η δ i j = 0 ∨ S.planeOverlap W ε η δ i j = 1) :
    let E := eigHalf W δ
    let A := S.compressed E (halfMass rootFive ε δ) i
    let B := S.compressed E (halfMass rootFive η δ) j
    A = B ∨ A = E - B := by
  intro E A B
  obtain ⟨_, at1, ah, ai⟩ := (d.quartets ε δ he hd).2.2.1 i hi
  obtain ⟨_, bt1, bh, bi⟩ := (d.quartets η δ hf hd).2.2.1 j hj
  obtain ⟨eh, et, _, ee⟩ := d.planes δ hd
  obtain ⟨eb, be⟩ := S.support_compressed ee (halfMass rootFive η δ) j
  have ae := (S.support_compressed ee (halfMass rootFive ε δ) i).2
  change (A*B).trace = 0 ∨ (A*B).trace = 1 at h
  rcases h with z | o
  · right
    have ch : (E - B)ᴴ = E - B := by rw [conjTranspose_sub, eh, bh]
    have ci : (E - B) * (E - B) = E - B := by
      rw [sub_mul, mul_sub, mul_sub, ee, eb, be, bi, sub_self, sub_zero]
    have ct : (E - B).trace = 1 := by rw [trace_sub, et, bt1]; norm_num
    apply (overlap_range ah ch ai ci at1 ct).2.2
    rw [mul_sub, ae, trace_sub, at1, z, sub_zero, Complex.one_re]
  · left
    apply (overlap_range ah bh ai bi at1 bt1).2.2
    rw [o, Complex.one_re]

end Sic4.SIC

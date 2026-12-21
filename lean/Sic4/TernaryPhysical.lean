import Sic4.TernaryIntegral
import Sic4.TernaryPlace
import Sic4.TernaryFiber
import Sic4.Marked

/-! Physical charts and marked phases at a common place above three. -/

noncomputable section
namespace Sic4.SIC
open Matrix IsLocalRing FourierTail

theorem physical_chart_three (V : ValuationSubring ℂ) [CharP (ResidueField V) 3]
    (S : SIC) (a : Label) :
    ∃ G ∈ ternaryChart (ResidueField V) a, G.rank = 4 ∧
      ∀ i j, Reduces V (S.chartGram a i j) (G i j) ∧ G i j ≠ 0 := by
  obtain ⟨R,r,ha,red⟩ := chart_specialization_three V (S.chartGram_mem a)
  exact ⟨R.gramMatrix,⟨r.le,R.unit,R.angle,ha⟩,r,red⟩

/-- The valuation is chosen before the physical system or its marked label. -/
theorem common_place_three :
    ∃ (V : ValuationSubring ℂ) (_ : CharP (ResidueField V) 3),
      ∀ (S : SIC) (a : Label), ∃ G ∈ ternaryChart (ResidueField V) a, G.rank = 4 ∧
        ∀ i j, Reduces V (S.chartGram a i j) (G i j) ∧ G i j ≠ 0 := by
  obtain ⟨V,h⟩ := exists_place_three ℂ
  letI := h
  exact ⟨V,h,physical_chart_three V⟩

private theorem real_root_sq : (Real.sqrt 5 : ℂ)^2 = 5 := by
  exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)

/-- The same positive real square root fixes the sign at every mark. -/
theorem sqrt_five_three (V : ValuationSubring ℂ) [CharP (ResidueField V) 3] :
    ∃ j : ResidueField V, Reduces V (Real.sqrt 5 : ℂ) j ∧ j^2 = -1 := by
  have five : Reduces V 5 5 := by simpa using reduces_nat V 5
  have mem : (Real.sqrt 5 : ℂ) ∈ V := by
    rcases V.mem_or_inv_mem (Real.sqrt 5 : ℂ) with h|h
    · exact h
    have nz : (Real.sqrt 5 : ℂ) ≠ 0 := by
      intro e
      have sq := real_root_sq
      rw [e] at sq
      norm_num at sq
    have prod := V.mul_mem _ _ five.mem h
    rw [← real_root_sq, sq, mul_inv_cancel_right₀ nz] at prod
    exact prod
  obtain ⟨j,hj⟩ := red_of_mem mem
  have eq := hj.sq
  rw [real_root_sq] at eq
  have h3 : (3 : ResidueField V) = 0 := by simpa using CharP.cast_eq_zero (ResidueField V) 3
  refine ⟨j,hj,?_⟩
  rw [eq.unique five]
  linear_combination 2 * h3

/-- All oriented phases reduce to cyclic products in the same scaled chart,
even for triples not containing its anchor. -/
theorem marked_phase_three {V : ValuationSubring ℂ} {j : ResidueField V}
    (root : Reduces V (Real.sqrt 5 : ℂ) j) (S : SIC) (a : Label)
    {G : Matrix Label Label (ResidueField V)} (red : ∀ u v, Reduces V (S.chartGram a u v) (G u v))
    (x y z : Label) :
    Reduces V (S.markedPhase x y z) ((j * G x y) * (j * G y z) * (j * G z x)) := by
  have cycle : S.triple x y z = S.chartGram a x y * S.chartGram a y z * S.chartGram a z x := by
    have hx := S.overlap_nonzero a x
    have hy := S.overlap_nonzero a y
    have hz := S.overlap_nonzero a z
    simp only [triple, chartGram, of_apply]
    field_simp
  rw [markedPhase, cycle, ← real_root_sq]
  convert (root.sq.mul root).mul (((red x y).mul (red y z)).mul (red z x)) using 1
  ring

/-- The diagonal similarity making the off-diagonal anchor entries one. -/
def anchorScale {F : Type} [Field F] (j : F) (a i : Label) : F :=
  if i = a then 1 else j

/-- G is the reduced row chart, T its scalar multiple and U its
anchor-normalized form. All three are in the same residue field. -/
structure TernaryForm (V : ValuationSubring ℂ) (j : ResidueField V) (S : SIC) (a : Label)
    (G T U : Matrix Label Label (ResidueField V)) : Prop where
  chart : G ∈ ternaryChart (ResidueField V) a
  rankG : G.rank = 4
  red : ∀ i k, Reduces V (S.chartGram a i k) (G i k) ∧ G i k ≠ 0
  scale : T = j • G
  rankT : T.rank = 4
  diagT : ∀ i, T i i = j
  oppT : ∀ i k, i ≠ k → T i k * T k i = 1
  phase : ∀ x y z, Reduces V (S.markedPhase x y z) (T x y * T y z * T z x)
  gauge : ∀ i k, U i k = anchorScale j a i * T i k / anchorScale j a k
  rankU : U.rank = 4
  diagU : ∀ i, U i i = j
  oppU : ∀ i k, i ≠ k → U i k * U k i = 1
  anchor : ∀ i, i ≠ a → U a i = 1 ∧ U i a = 1
  marked : ∀ i k, i ≠ a → k ≠ a → Reduces V (S.markedPhase a i k) (U i k)

private theorem diag_unit {F : Type} [Field F] {d : Label → F} (nz : ∀ i, d i ≠ 0) :
    IsUnit (diagonal d).det := by
  rw [det_diagonal, isUnit_iff_ne_zero]
  exact Finset.prod_ne_zero_iff.mpr fun i _ => nz i

/-- A fixed place and a fixed residue j work simultaneously for all
physical arrays and all choices of the anchor. -/
theorem physical_three (V : ValuationSubring ℂ) [CharP (ResidueField V) 3] :
    ∃ j : ResidueField V, Reduces V (Real.sqrt 5 : ℂ) j ∧ j^2 = -1 ∧
      ∀ (S : SIC) (a : Label), ∃ G T U, TernaryForm V j S a G T U := by
  obtain ⟨j,root,square⟩ := sqrt_five_three V
  refine ⟨j,root,square,fun S a => ?_⟩
  obtain ⟨G,chart,rankG,red⟩ := physical_chart_three V S a
  have nj : j ≠ 0 := by
    intro e
    rw [e,sq,zero_mul] at square
    exact neg_ne_zero.mpr one_ne_zero square.symm
  let T := j • G
  let d := anchorScale j a
  let U := diagonal d * T * diagonal (fun i => (d i)⁻¹)
  have nd (i) : d i ≠ 0 := by
    unfold d anchorScale
    split
    · exact one_ne_zero
    · exact nj
  have rt : T.rank = 4 := by
    have eq : T = diagonal (fun _ => j) * G := by ext; rw [diagonal_mul]; rfl
    rw [eq, rank_mul_eq_right_of_isUnit_det _ _ (diag_unit (fun _ => nj)), rankG]
  have dt (i) : T i i = j := by
    change j * G i i = j
    rw [chart.2.1, mul_one]
  have ot (i k) (ne : i ≠ k) : T i k * T k i = 1 := by
    change j * G i k * (j * G k i) = 1
    have hz := root.sq
    rw [real_root_sq] at hz
    have five : Reduces V 5 5 := by simpa using reduces_nat V 5
    rw [mul_mul_mul_comm, ← sq, chart.2.2.1 i k ne, ← hz.unique five,
      one_div, mul_inv_cancel₀ (pow_ne_zero _ nj)]
  have phase (x y z) : Reduces V (S.markedPhase x y z) (T x y * T y z * T z x) :=
    marked_phase_three root S a (fun i k => (red i k).1) x y z
  have gauge (i k) : U i k = d i * T i k / d k := by
    unfold U
    rw [mul_diagonal, diagonal_mul, div_eq_mul_inv]
  have ou (i k) (ne : i ≠ k) : U i k * U k i = 1 := by
    rw [gauge,gauge,div_mul_div_comm,mul_mul_mul_comm,ot i k ne,mul_one,
      mul_comm (d i),div_self (mul_ne_zero (nd k) (nd i))]
  refine ⟨G,T,U,chart,rankG,red,rfl,rt,dt,ot,phase,gauge,?_,?_,ou,?_,?_⟩
  · unfold U
    rw [rank_mul_eq_left_of_isUnit_det _ _ (diag_unit (fun i => inv_ne_zero (nd i))),
      rank_mul_eq_right_of_isUnit_det _ _ (diag_unit nd),rt]
  · intro i
    rw [gauge,dt,mul_comm,mul_div_cancel_right₀ _ (nd i)]
  · intro i hi
    have e : U a i = 1 := by
      rw [gauge]
      simp [d,anchorScale,hi,T,chart.2.2.2,nj]
    exact ⟨e,by simpa only [e,mul_one] using ou i a hi⟩
  · intro i k hi hk
    have e : U i k = T i k := by
      rw [gauge,show d i = j from if_neg hi,show d k = j from if_neg hk,
        mul_comm,mul_div_cancel_right₀ _ nj]
    have at' : T a i = T a k := by simp [T,chart.2.2.2]
    have r := phase a i k
    rw [at',mul_right_comm,ot a k hk.symm,one_mul] at r
    rw [e]
    exact r

end Sic4.SIC

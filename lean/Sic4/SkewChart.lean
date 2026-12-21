import Sic4.TernaryPhysical
import Sic4.FourierExterior
import Sic4.OrientedField
import Sic4.FourierPivot

/-! A purely imaginary triple can extend to at most one quartet
of purely imaginary triangles. The exceptional value for two
extensions contradicts integrality at the prime three. -/
noncomputable section
namespace Sic4.SIC
open Matrix IsLocalRing FourierTail
open scoped Matrix

variable (S : SIC)

/-- All triangles with distinct vertices in this set have imaginary trace. -/
def SkewSet (A : Finset Label) : Prop :=
  ∀ i ∈ A, ∀ j ∈ A, ∀ k ∈ A, i ≠ j → i ≠ k → j ≠ k → (S.triple i j k).re = 0

theorem chart_avoids_two_thirds (a x y : Label) :
    3 * (S.chartGram a x y + S.chartGram a y x) ≠ 2 := by
  obtain ⟨V,hV⟩ := exists_place_three ℂ
  letI : CharP (ResidueField V) 3 := hV
  obtain ⟨G,_,_,red⟩ := physical_chart_three V S a
  have two : Reduces V 2 2 := by simpa using reduces_nat V 2
  have three : Reduces V 3 3 := by simpa using reduces_nat V 3
  intro he
  have res := three.mul ((red x y).1.add (red y x).1)
  rw [he] at res
  have z := res.unique two
  have e : (3 : ResidueField V) = 0 := by simpa using CharP.cast_eq_zero (ResidueField V) 3
  rw [e,zero_mul] at z
  exact one_ne_zero (show (1 : ResidueField V) = 0 by linear_combination e + z)

/-- The chart differs from the original principal Gram matrix
by diagonal similarity. -/
theorem chart_minor_nonneg (a : Label) (p : Fin 4 → Label) :
    0 ≤ ((S.chartGram a).submatrix p p).det.re := by
  let B : Matrix (Fin 4) (Fin 4) ℂ := Matrix.of fun k i => S.v (p i) k
  let D := diagonal fun i => overlap (S.v a) (S.v (p i))
  have eq : (S.chartGram a).submatrix p p * D = D * (Bᴴ * B) := by
    ext i j
    unfold D
    rw [mul_diagonal,diagonal_mul]
    change _ / overlap (S.v a) (S.v (p j)) * overlap (S.v a) (S.v (p j)) = _
    rw [div_mul_cancel₀ _ (S.overlap_nonzero _ _)]
    rfl
  have nz : D.det ≠ 0 := by
    unfold D
    rw [det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun _ _ => S.overlap_nonzero _ _
  have e := congrArg Matrix.det eq
  rw [det_mul,det_mul,mul_comm (det D),det_mul,det_conjTranspose] at e
  rw [mul_right_cancel₀ nz e,Complex.star_def,← Complex.normSq_eq_conj_mul_self,
    Complex.ofReal_re]
  exact Complex.normSq_nonneg _

private def skewBlock (p q r : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  !![1,1,1,1; 1/5,1,p,q; 1/5,-p,1,r; 1/5,-q,-r,1]

set_option maxHeartbeats 1000000 in
private theorem skew_det (p q r : ℂ) :
    (skewBlock p q r).det = 2/5 + p^2 + q^2 + r^2 - (p-q+r)^2/5 := by
  rw [det_succ_row_zero]
  simp [Fin.sum_univ_four,det_fin_three,submatrix_apply,skewBlock,Fin.succAbove]
  ring

private theorem skew_form (p q r : ℂ) (hp : p^2 = -1/5)
    (hq : q^2 = -1/5) (hr : r^2 = -1/5)
    (pos : 0 ≤ (skewBlock p q r).det.re) :
    q = -p ∧ r = p ∧ (skewBlock p q r).det = 4/25 := by
  have bad (e : (p-q+r)^2 = -1/5) : False := by
    rw [skew_det,hp,hq,hr,e] at pos
    norm_num [Complex.div_re] at pos
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hq.trans hp.symm) with eq|eq
  · exact (bad (by rw [eq,sub_self,zero_add,hr])).elim
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hr.trans hp.symm) with f|f
  · refine ⟨eq,f,?_⟩
    rw [skew_det,hp,hq,hr,eq,f]
    linear_combination -9/5 * hp
  · exact (bad (by rw [eq,f];linear_combination hp)).elim


private theorem skew_pair {a b c : Label} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (im : (S.triple a b c).re = 0) :
    S.chartGram a c b = -S.chartGram a b c ∧ S.chartGram a b c ^ 2 = -1/5 := by
  have neg : S.triple a c b = -S.triple a b c := by
    rw [← S.triple_reverse,Complex.star_def]
    apply Complex.ext <;> simp [im]
  rw [chart_triple,chart_triple,if_neg ab,if_neg ac] at neg
  have e : S.chartGram a c b = -S.chartGram a b c := by linear_combination 5 * neg
  have u := (S.chartGram_mem a).2.2.1 b c bc
  rw [e] at u
  exact ⟨e,by linear_combination -u⟩

/-- In a chart at the first vertex the three remaining imaginary
entries follow a cycle, and the principal determinant is 4/25. -/
theorem skew_chart {a b c x : Label} (ab : a ≠ b) (ac : a ≠ c) (ax : a ≠ x)
    (bc : b ≠ c) (bx : b ≠ x) (cx : c ≠ x)
    (u : (S.triple a b c).re = 0) (v : (S.triple a b x).re = 0)
    (w : (S.triple a c x).re = 0) :
    let G := S.chartGram a
    G b c ^ 2 = -1/5 ∧ G c b = -G b c ∧ G b x = -G b c ∧ G c x = G b c ∧
    G x b = G b c ∧ G x c = -G b c ∧
      (G.submatrix ![a,b,c,x] ![a,b,c,x]).det = 4/25 := by
  intro G
  obtain ⟨cb,pp⟩ := S.skew_pair ab ac bc u
  obtain ⟨xb,qq⟩ := S.skew_pair ab ax bx v
  obtain ⟨xc,rr⟩ := S.skew_pair ac ax cx w
  obtain ⟨_,diag,pair,row⟩ := S.chartGram_mem a
  have back (j : Label) (hj : a ≠ j) : S.chartGram a j a = 1/5 := by
    simpa only [row,one_mul] using pair a j hj
  have form : G.submatrix ![a,b,c,x] ![a,b,c,x] = skewBlock (G b c) (G b x) (G c x) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [skewBlock,G,row,diag,back b ab,back c ac,back x ax,cb,xb,xc]
  have pos := S.chart_minor_nonneg a ![a,b,c,x]
  rw [show S.chartGram a = G from rfl,form] at pos
  obtain ⟨e,f,det⟩ := skew_form _ _ _ pp qq rr pos
  exact ⟨pp,cb,e,f,xb.trans (by rw [e,neg_neg]),xc.trans (by rw [f]),by rw [form];exact det⟩

end Sic4.SIC

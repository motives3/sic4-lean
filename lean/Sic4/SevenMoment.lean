import Sic4.SixResidual
import Sic4.SignSpan

/-! A difference of third moments on arbitrary physical inputs.
No symmetry of either set is required. -/
noncomputable section
namespace Sic4.Seven
open Matrix Finset
open scoped Matrix

abbrev Test := Vec → ℂ
def lin (u : Vec) : Test := fun x => overlap u x
def mon (S : SIC) (J : Finset Label) : Test := ∏ i ∈ J, lin (S.v i)
def Q (S T : SIC) (f g : Test) : ℂ :=
  (∑ i ∈ (S.common T)ᶜ, f (S.v i) * star (g (S.v i))) -
    ∑ i ∈ (T.common S)ᶜ, f (T.v i) * star (g (T.v i))

theorem reverse (S T : SIC) (f g : Test) : Q S T f g = star (Q S T g f) := by
  simp only [Q, star_sub, star_sum, StarMul.star_mul, star_star]

theorem lin_star (x u : Vec) : star (lin u x) = star x ⬝ᵥ u :=
  (Matrix.star_dotProduct x u).symm

theorem mixed (S T : SIC) (a b c d : Vec) :
    Q S T (lin a * lin b) (lin c * lin d) = 0 := by
  unfold Q
  apply sub_eq_zero.mpr
  simpa only [Pi.mul_apply,StarMul.star_mul,lin_star,← mul_assoc] using
    S.residual_two_design T (star a) (star b) d c

theorem extract (S T : SIC) (k : Label) (hk : k ∈ S.common T)
    (f g : Test) :
    Q S T (lin (S.v k) * f) (lin (S.v k) * g) = (1/5 : ℂ) * Q S T f g := by
  have one (U V : SIC) (j : Label) (e : S.P k = V.P j) (m : Label) (hm : S.P k = U.P m) (i : Label)
      (hi : i ∈ (U.common V)ᶜ) : lin (S.v k) (U.v i) * star (lin (S.v k) (U.v i)) = 1/5 := by
    have d : (S.P k * U.P i).trace = 1/5 := by
      by_cases eq : U.P i = S.P k
      · exact (mem_compl.mp hi ((U.mem_common V _).mpr ⟨j,eq.trans e⟩)).elim
      rw [hm,U.tr_pair,if_neg (show m ≠ i by rintro rfl; exact eq hm.symm)]
    rw [SIC.P,SIC.P,vecMulVec_mul_vecMulVec,trace_vecMulVec,dotProduct_smul,
      smul_eq_mul,dotProduct_comm (S.v k)] at d
    rw [lin_star]
    exact d
  obtain ⟨j,hj⟩ := (S.mem_common T k).mp hk
  unfold Q
  rw [mul_sub,mul_sum,mul_sum]
  congr 1
  · apply sum_congr rfl
    intro i hi
    simp only [Pi.mul_apply, StarMul.star_mul]
    rw [← one S T j hj k rfl i hi]
    ring
  · apply sum_congr rfl
    intro i hi
    simp only [Pi.mul_apply, StarMul.star_mul]
    rw [← one T S k rfl j hj i hi]
    ring

theorem two (S : SIC) (I : Finset Label) (hi : I.card = 2) :
    ∃ a b : Vec, mon S I = lin a * lin b := by
  obtain ⟨i,j,ne,rfl⟩ := card_eq_two.mp hi
  exact ⟨S.v i,S.v j,by simp [mon,ne]⟩

theorem meeting (S T : SIC) (I J : Finset Label) (h : I ⊆ S.common T)
    (ci : I.card = 3) (cj : J.card = 3) (meet : (I ∩ J).Nonempty) :
    Q S T (mon S I) (mon S J) = 0 := by
  obtain ⟨k,hk⟩ := meet
  obtain ⟨ki,kj⟩ := mem_inter.mp hk
  have split (B : Finset Label) (b : k ∈ B) :
      mon S B = lin (S.v k) * mon S (B.erase k) :=
    (mul_prod_erase B (fun i => lin (S.v i)) b).symm
  obtain ⟨a,b,e⟩ := two S _ (show (I.erase k).card = 2 by rw [card_erase_of_mem ki,ci])
  obtain ⟨c,d,f⟩ := two S _ (show (J.erase k).card = 2 by rw [card_erase_of_mem kj,cj])
  rw [split I ki,split J kj,extract S T k (h ki),e,f,mixed,mul_zero]

end Sic4.Seven

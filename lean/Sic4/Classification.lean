import Sic4.InvolutionRatio
import Sic4.InvolutionGram
import Sic4.InvolutionPositive
import Sic4.ThirdClassification
import Sic4.GroupQuartet
import Sic4.WeylAction
import Sic4.RealSign
import Sic4.MixedObstruction

/-! A single nonidentity projective unitary symmetry suffices in dimension four.
The remaining alternative is a configuration with trivial unitary stabilizer. -/

noncomputable section
namespace Sic4.SIC
open Matrix
open scoped Matrix

variable {S : SIC} {W : Mat} {σ : Equiv.Perm Label}

theorem InvolutionData.zero_pair (d : S.InvolutionData W σ) :
    ∃ i ∈ S.pairReps W σ rootFive 1, ∃ j ∈ S.pairReps W σ rootFive 1,
      i ≠ j ∧ S.component W (-1) i j = 0 := by
  have hn : (-1:ℂ)^2 = 1 := by norm_num
  apply quartet_zero (S.component W 1) (S.component W (-1))
    (halfMass rootFive 1 1) (halfMass rootFive 1 (-1)) _
    (d.quartets 1 1 (one_pow _) (one_pow _)).1
    (d.component_star 1 (one_pow _)) (d.component_star (-1) hn)
    (d.component_diagonal 1 (one_pow _)) (d.component_diagonal (-1) hn)
    (d.component_sum 1 (one_pow _)) (d.component_sum (-1) hn)
  · intro i hi j hj hne
    have r : i ≠ σ j := by
      intro he
      have h := (Finset.mem_filter.mp hi).2
      rw [he, d.period] at h
      exact lt_asymm h (Finset.mem_filter.mp hj).2
    exact (d.cross i j hne r).2
  · intro i hi j hj hne zero
    have h := (S.heavy_overlap d 1 (one_pow _) hne hi hj).1
    rw [S.planeOverlap_component d 1 1 1 (one_pow _) i j, zero, map_zero,
      Complex.ofReal_zero, mul_zero, Complex.zero_re] at h
    exact lt_irrefl _ h

theorem standard_of_involution (S : SIC) (σ : Equiv.Perm Label)
    (h : σ ∈ S.symmetryGroup) (ho : orderOf σ = 2) : S.IsStandard := by
  obtain ⟨U,hu,ha⟩ := (S.mem_symmetryGroup σ).mp h
  have per (i : Label) : σ (σ i) = i := by
    change (σ^2) i = i
    rw [← ho,pow_orderOf_eq_one]
    rfl
  have hm : ∃ i, σ i ≠ i := by
    by_contra! h
    have he : σ = 1 := Equiv.ext h
    rw [he, orderOf_one] at ho
    contradiction
  obtain ⟨c,_,d⟩ := S.involution_structure hu ha per hm
  obtain ⟨i,hi,j,hj,hne,hz⟩ := d.zero_pair
  obtain ⟨T,eq,p⟩ := d.positive_of_zero i j hi hj hne hz
  obtain ⟨_,e⟩ := p.standard
  exact ⟨_,eq.trans e⟩

/-- No transitivity, prior choice of fiducial, or covariance is assumed. -/
theorem standard_of_symmetry (S : SIC) (σ : Equiv.Perm Label)
    (h : σ ∈ S.symmetryGroup) (hne : σ ≠ 1) : S.IsStandard := by
  obtain ⟨τ,ht,⟨ho,_⟩ | ⟨ho,_⟩⟩ := S.symmetry_reduction σ h hne
  · exact S.standard_of_involution τ ht ho
  · exact S.standard_of_third τ ht ho

theorem standard_of_real (S : SIC) (b : Fin 4 → Label) (hb : Function.Injective b)
    (hg : ∀ i j, i ≠ j → overlap (S.v (b i)) (S.v (b j)) ^ 2 = 1/5) :
    S.IsStandard := by
  obtain ⟨T,eq,k⟩ := S.real_sign_cases b hb hg
  obtain ⟨_,e⟩ := (k.resolve_right T.no_mixed).standard
  exact ⟨_,eq.trans e⟩

theorem standard_iff_weyl (S : SIC) : S.IsStandard ↔ S.WeylCovariant := by
  refine ⟨IsStandard.weyl, fun h => ?_⟩
  obtain ⟨T,e,k⟩ := S.positive_of_transitive h.transitive
  obtain ⟨_,f⟩ := k.standard
  exact ⟨_,e.trans f⟩

theorem standard_iff_order (S : SIC) : S.IsStandard ↔ Nat.card S.symmetryGroup = 48 := by
  refine ⟨IsStandard.order, fun h => ?_⟩
  have hd : 3 ∣ Nat.card S.symmetryGroup := by rw [h]; decide
  letI : Fact (Nat.Prime 3) := ⟨by decide⟩
  obtain ⟨g,hg⟩ := exists_prime_orderOf_dvd_card' 3 hd
  exact S.standard_of_third g g.property (by rw [Subgroup.orderOf_coe, hg])

theorem standard_iff_nontrivial (S : SIC) :
    S.IsStandard ↔ ∃ σ ∈ S.symmetryGroup, σ ≠ 1 := by
  constructor
  · intro h
    have hd : 3 ∣ Nat.card S.symmetryGroup := by rw [h.order]; decide
    letI : Fact (Nat.Prime 3) := ⟨by decide⟩
    obtain ⟨g,hg⟩ := exists_prime_orderOf_dvd_card' 3 hd
    refine ⟨g,g.property,?_⟩
    intro he
    rw [← Subgroup.orderOf_coe, he, orderOf_one] at hg
    contradiction
  · rintro ⟨σ,h,hn⟩
    exact S.standard_of_symmetry σ h hn

theorem symmetry_dichotomy (S : SIC) :
    Nat.card S.symmetryGroup = 1 ∨ (S.IsStandard ∧ Nat.card S.symmetryGroup = 48) := by
  by_cases e : S.IsStandard
  · exact Or.inr ⟨e,e.order⟩
  left
  rw [standard_iff_nontrivial] at e
  push_neg at e
  haveI : Subsingleton S.symmetryGroup :=
    ⟨fun x y => Subtype.ext ((e x x.property).trans (e y y.property).symm)⟩
  exact Nat.card_eq_one_iff_unique.mpr ⟨inferInstance,inferInstance⟩

/-- The projective permutation is the only symmetry hypothesis. -/
theorem single_symmetry (S : SIC) (U : Mat) (σ : Equiv.Perm Label)
    (hu : Uᴴ * U = 1) (act : S.PermutesRays U σ) (moves : ∃ i, σ i ≠ i) :
    S.IsStandard ∧ S.WeylCovariant ∧ Nat.card S.symmetryGroup = 48 := by
  obtain ⟨i,hi⟩ := moves
  have h := S.standard_of_symmetry σ ⟨U,hu,act⟩ (fun he => hi (he ▸ rfl))
  exact ⟨h,h.weyl,h.order⟩

end Sic4.SIC

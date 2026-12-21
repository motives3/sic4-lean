import Sic4.QuartetMatch
import Sic4.ThirdQuartet
import Sic4.ThirdSimple
import Sic4.Equivalence

/-! Classification from a positive quartet, and from one order-three symmetry.
The reference frame enters only at the last comparison. -/

noncomputable section
namespace Sic4

namespace Quartet
variable {S T : SIC} (Q : Quartet S) (D : Quartet T)

include Q D in
theorem equivalent : ∃ σ : Equiv.Perm Label, S.EquivalentVia T σ := by
  obtain ⟨p,hp⟩ := Q.matching D
  choose f hf using hp
  have inj : Function.Injective f := by
    intro x y he
    apply Q.code_inj
    funext j
    rw [hf, hf, he]
  let σ : Equiv.Perm Label := Equiv.ofBijective f ⟨inj,Finite.surjective_of_injective inj⟩
  have he (x : Label) : (∑ i, Q.code x i) = ∑ i, D.code (σ x) i := by
    rw [← Equiv.sum_comp p (D.code (σ x))]
    exact Finset.sum_congr rfl fun i _ => hf x i
  have same (x y : Label) : overlap (Q.rep x) (Q.rep y) = overlap (D.rep (σ x)) (D.rep (σ y)) := by
    apply mul_left_cancel₀ c_ne
    rw [Q.rep_code, D.rep_code, he, he]
    congr 1
    unfold overlap dotProduct
    rw [← Equiv.sum_comp p (fun i => star (D.code (σ x)) i * D.code (σ y) i)]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Pi.star_apply, hf, σ, Equiv.ofBijective_apply]
  refine ⟨σ, S.equivalentVia_of_gram T σ (fun i => star (Q.gauge i) * D.gauge (σ i)) ?_⟩
  intro i j
  have eq (x : Label) :
      (star (Q.gauge x) * D.gauge (σ x)) • T.v (σ x) =
        star (Q.gauge x) • D.rep (σ x) := by rw [rep, smul_smul]
  rw [eq, eq]
  have scale (x : Vec) (z : ℂ) : star (z • x) = star z • star x := by funext l; simp
  rw [overlap, scale, star_star, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, smul_eq_mul, ← overlap, ← same, Q.rep_overlap]
  have cancel (x : Label) : Q.gauge x * star (Q.gauge x) = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Q.gauge_unit, Complex.ofReal_one]
  linear_combination Q.gauge j * star (Q.gauge j) * overlap (S.v i) (S.v j) * cancel i +
    overlap (S.v i) (S.v j) * cancel j

end Quartet

namespace SIC

def IsStandard (S : SIC) : Prop := ∃ σ : Equiv.Perm Label, S.EquivalentVia standard σ

variable {S T : SIC}

theorem PositiveQuartet.equivalent (h : S.PositiveQuartet) (k : T.PositiveQuartet) :
    ∃ σ : Equiv.Perm Label, S.EquivalentVia T σ := by
  obtain ⟨b,hb,hg⟩ := h
  obtain ⟨c,hc,he⟩ := k
  exact Quartet.equivalent (S := S) (T := T) ⟨b,hb,hg⟩ ⟨c,hc,he⟩

theorem PositiveQuartet.standard (h : S.PositiveQuartet) : S.IsStandard := by
  obtain ⟨R,e,k⟩ := Sic4.standard.positive_of_third Walsh.cycle Walsh.cycle_mem Walsh.cycle_order
  obtain ⟨σ,j⟩ := h.equivalent k
  exact ⟨_, j.trans e.symm⟩

theorem IsStandard.weyl (h : S.IsStandard) : S.WeylCovariant := by
  obtain ⟨_,he⟩ := h
  exact he.weyl_iff.mpr standard_weyl_covariant

theorem IsStandard.order (h : S.IsStandard) : Nat.card S.symmetryGroup = 48 := by
  obtain ⟨_,he⟩ := h
  exact he.card_eq.trans standard_symmetry_order

theorem ThirdData.separated {W : Mat} {σ : Equiv.Perm Label} {a : Label}
    (d : S.ThirdData W σ a) (ho : orderOf σ = 3) :
    Set.InjOn (S.phase W) (↑(thirdReps σ) : Set Label) ∧
      ∀ i ∈ thirdReps σ, ∀ j ∈ thirdReps σ, S.phase W i + S.phase W j ≠ 0 :=
  third_simple _ _ (by intro X; rw [d.factor ho, d.phase_product ho])

/-- An order-three symmetry suffices, even without any assumed transitivity. -/
theorem standard_of_third (S : SIC) (σ : Equiv.Perm Label)
    (h : σ ∈ S.symmetryGroup) (ho : orderOf σ = 3) : S.IsStandard := by
  obtain ⟨T,eq,hT⟩ := S.positive_of_third σ h ho
  obtain ⟨_,e⟩ := hT.standard
  exact ⟨_,eq.trans e⟩

theorem weyl_of_third (S : SIC) (σ : Equiv.Perm Label)
    (h : σ ∈ S.symmetryGroup) (ho : orderOf σ = 3) :
    S.WeylCovariant ∧ Nat.card S.symmetryGroup = 48 :=
  ⟨(S.standard_of_third σ h ho).weyl, (S.standard_of_third σ h ho).order⟩

end SIC
end Sic4

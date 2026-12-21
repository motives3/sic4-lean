import Sic4.FivePencil
import Sic4.SixTest

/-! Common five-label measurements and mixed cubic moments. -/
noncomputable section
namespace Sic4.Five
open Matrix Sic4.Six Finset
open scoped Matrix

theorem value_orth (S T : SIC) (N : Pencil) (u : Vec) :
    (∑ i ∈ (S.common T)ᶜ, value N (S.v i) * (star (S.v i) ⬝ᵥ u)) =
    ∑ i ∈ (T.common S)ᶜ, value N (T.v i) * (star (T.v i) ⬝ᵥ u) := by
  have expand (x : Vec) : value N x * (star x ⬝ᵥ u) =
      ∑ j : Coord, ∑ l : Coord,
        (coord j ⬝ᵥ x) * (N j l ⬝ᵥ x) * (star x ⬝ᵥ coord l) * (star x ⬝ᵥ u) := by
    have right (l : Coord) : star x ⬝ᵥ coord l = star x l := by
      rw [dotProduct_comm, coord_dot]
    change (∑ j : Coord, (∑ l : Coord, star x l * (N j l ⬝ᵥ x)) * x j) *
      (star x ⬝ᵥ u) = _
    simp only [Finset.sum_mul, coord_dot, right]
    refine sum_congr rfl fun j _ => sum_congr rfl fun l _ => ?_
    ring
  simp only [expand]
  rw [sum_comm, sum_comm (s := (T.common S)ᶜ)]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_comm, sum_comm (s := (T.common S)ᶜ)]
  refine sum_congr rfl fun l _ => ?_
  exact S.residual_two_design T (coord j) (N j l) (coord l) u

def base (t : I → Label) : Finset Label := (slots.erase k).image t

theorem base_residual (S T : SIC) (t : I → Label) (h : base t ⊆ S.common T) :
    (∀ i ∈ (S.common T)ᶜ, eqs (measure S t) (S.v i)) ∧
    (∀ i ∈ (T.common S)ᶜ, eqs (measure S t) (T.v i)) := by
  have mem (j : I) (jr : j ≠ r) (js : j ≠ s) (jk : j ≠ k) : t j ∈ S.common T :=
    h (mem_image_of_mem t (mem_erase.mpr ⟨jk, (mem_slots j).mpr ⟨jr,js⟩⟩))
  have vanish (X : SIC) (i j : Label) (l : I) (ne : j ≠ i) (hj : S.P (t l) = X.P j) :
      star (X.v i) ⬝ᵥ (measure S t l *ᵥ X.v i) = 0 := by
    have q : (measure S t l * X.P i).trace = 0 := by
      rw [Six.measure, hj, sub_mul, one_mul, smul_mul_assoc, trace_sub, trace_smul,
        smul_eq_mul, X.tr_pair, if_neg ne, X.tr_P]
      norm_num
    rw [SIC.P, mul_vecMulVec, trace_vecMulVec, dotProduct_comm] at q
    exact q
  constructor
  · intro i hi j jr js jk
    exact vanish S i (t j) j (fun e => mem_compl.mp hi (e ▸ mem j jr js jk)) rfl
  · intro i hi j jr js jk
    obtain ⟨l,hl⟩ := (S.mem_common T _).mp (mem j jr js jk)
    have ne : l ≠ i := by
      rintro rfl
      exact mem_compl.mp hi ((T.mem_common S _).mpr ⟨t j,hl.symm⟩)
    exact vanish T i l j ne hl

end Sic4.Five

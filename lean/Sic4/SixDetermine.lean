import Sic4.SixVary
import Sic4.SixTransverse

/-! Locating a determining set by changing at most one measurement. -/
noncomputable section
namespace Sic4.Six
open Finset Matrix

theorem different_values (S : SIC) :
    ∃ (t : I → Label) (i j : Label), away t i ∧ away t j ∧
      jac (measure S t) (S.v i) ≠ jac (measure S t) (S.v j) := by
  obtain ⟨t,nz⟩ := transverse S 0
  obtain ⟨k,i,j,h⟩ := vary_one S t 0 nz (Sum.inl 1) (by decide) (by decide)
  exact ⟨_,i,j,h⟩

/-- At every ray, any invertible choice of six rows yields a
determining set after replacing at most one specified row. -/
theorem one_replacement (S : SIC) (fs : S.FullSpark4) (t : I → Label) (i : Label)
    (h : jac (measure S t) (S.v i) ≠ 0) (u : I) (ur : u ≠ r) (us : u ≠ s) :
    ∃ k : Label, (anchors (Function.update t u k)).card = 6 ∧
      determines S (anchors (Function.update t u k)) := by
  obtain ⟨k,a,b,ha,hb,ne⟩ := vary_one S t i h u ur us
  exact ⟨k,six_test S fs _ a b ha hb ne⟩

theorem determining_six (S : SIC) (fs : S.FullSpark4) :
    ∃ B : Finset Label, B.card = 6 ∧ determines S B := by
  obtain ⟨t,i,j,hi,hj,ne⟩ := different_values S
  exact ⟨anchors t,six_test S fs t i j hi hj ne⟩

theorem standard_iff_six (S : SIC) (fs : S.FullSpark4) :
    S.IsStandard ↔ ∀ B : Finset Label, B.card = 6 → mirror S B := by
  refine ⟨fun h B _ => mirror_of_standard S h B, fun all => ?_⟩
  obtain ⟨B,hb,d⟩ := determining_six S fs
  exact standard_of_mirror S B d (all B hb)

end Sic4.Six

import Sic4.FaceRank
import Sic4.FaceColor
import Sic4.TightFaceGlobal
import Sic4.SquareReference

/-! The three extensions of a tight negative face provide three
common anchors. In their gauge only the original triangle flips. -/

namespace Sic4.SIC
open Finset TwoGraph
open scoped Classical

variable {S T : SIC}

theorem signs_of_marked_squares (S T : SIC) (a : Label)
    (power : ∀ i j, T.triple a i j ^ 2 = S.triple a i j ^ 2) : S.TriangleSigns T := by
  intro i j k _ _ _
  apply sq_eq_one_iff.mp
  rw [triangleRatio,div_pow,S.squares_from_mark T a power,
    div_self (pow_ne_zero _ (S.triple_nz _ _ _))]

private theorem front (S T : SIC) (a i j : Label) (same : a = i ∨ a = j ∨ i = j) :
    S.triangleRatio T a i j = 1 := by
  rw [← S.trianglePhase_ratio T]
  rcases same with rfl|rfl|rfl <;> simp

theorem TriangleSigns.corner_imaginary (h : S.TriangleSigns T)
    (no : NoFive (S.faceColor T)) {t : Finset Label}
    (mem : t ∈ corners (S.faceColor T) true) (x y z : Label)
    (hx : x ∈ t) (hy : y ∈ t) (hz : z ∈ t)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) : (S.triple x y z).re = 0 := by
  let U := candidates (S.faceColor T) true t
  have tight : U.card = 3 := (mem_filter.mp mem).2
  have size := (mem_triangles.mp (mem_filter.mp mem).1).1
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < U.card by omega)
  have out := (mem_candidates.mp ha).1
  have inside := (mem_candidates.mp ha).2
  have common (k) (hk : k ∈ t) : Mono (S.faceColor T) false (insert k U) :=
    TwoGraph.other h.face_parity no size hk U (Subset.refl _)
  have agree (i) (hi : i ∈ U) (j) (hj : j ∈ U ∪ t) :
      (S.dephaseAt a).signGram i j = (T.dephaseAt a).signGram i j := by
    have e : S.triangleRatio T a i j = 1 := by
      by_cases eq : a = i ∨ a = j ∨ i = j
      · exact front S T a i j eq
      push Not at eq
      obtain ⟨ai,aj,ij⟩ := eq
      apply (h.face_false _ _ _ ai aj ij).mp
      have useK (k) (hk : k ∈ t) (jk : j ∈ insert k U) :
          S.faceColor T {a,i,j} = false :=
        common k hk _ (mem_powersetCard.mpr ⟨by
          simp [insert_subset_iff, ha,hi,jk],card_eq_three.mpr ⟨_,_,_,ai,aj,ij,rfl⟩⟩)
      rcases mem_union.mp hj with ju|jt
      · exact useK x hx (mem_insert_of_mem ju)
      · exact useK j jt (mem_insert_self _ _)
    change _ = overlap ((T.dephaseAt a).v i) ((T.dephaseAt a).v j)
    rw [dephase_triangleRatio S T,e,one_mul]
    rfl
  have flip (i) (hi : i ∈ t) (j) (hj : j ∈ t) (ij : i ≠ j) :
      (T.dephaseAt a).signGram i j = -(S.dephaseAt a).signGram i j := by
    have ai : a ≠ i := by rintro rfl; contradiction
    have aj : a ≠ j := by rintro rfl; contradiction
    have e : S.triangleRatio T a i j = -1 := (h.face_true _ _ _ ai aj ij).mp
      (inside _ (mem_powersetCard.mpr ⟨by simp [insert_subset_iff,hi,hj],
        card_eq_three.mpr ⟨_,_,_,ai,aj,ij,rfl⟩⟩))
    change overlap ((T.dephaseAt a).v i) ((T.dephaseAt a).v j) = _
    rw [dephase_triangleRatio S T,e,neg_one_mul]
    rfl
  have tr : S.triple x y z = (S.dephaseAt a).triple x y z :=
    (S.equivalentVia_iff_triple _ 1 x).mp (S.dephase_equivalent a) y z
  rw [tr]
  exact (S.dephaseAt a).face_rank_real_zero (T.dephaseAt a) U t tight agree flip
    x y z hx hy hz xy xz yz

end Sic4.SIC

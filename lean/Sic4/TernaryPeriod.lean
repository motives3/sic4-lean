import Sic4.TernaryFiber
import Sic4.TernaryIntegral
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Data.Fintype.Pigeonhole

/-! Finiteness and a common Frobenius period in a fixed field of
characteristic three. -/

namespace Sic4.SIC
open Matrix

theorem finite_ternary_chart (F : Type) [Field F] [CharP F 3] (a : Label) :
    (ternaryChart F a).Finite :=
  finite_fiber_of_units (fun _ _ V _ R ha => integral_three V R ha) F

/-- Mapping a factorization through four coordinates preserves the rank
bound, and a field map preserves the normalized entries and products. -/
theorem ternaryChart_map {F L : Type} [Field F] [Field L] {a : Label}
    {G : Matrix Label Label F} (h : G ∈ ternaryChart F a) (f : F →+* L) :
    G.map f ∈ ternaryChart L a := by
  refine ⟨?_,?_,?_,?_⟩
  · obtain ⟨U,W,eq⟩ := Reciprocal.rank_factor G h.1
    rw [eq,Matrix.map_mul]
    exact (rank_mul_le_left _ _).trans ((U.map f).rank_le_card_width.trans_eq (Fintype.card_fin _))
  · intro i
    rw [Matrix.map_apply,h.2.1,map_one]
  · intro i j ne
    rw [Matrix.map_apply,Matrix.map_apply,← map_mul,h.2.2.1 i j ne,map_div₀,map_one,map_ofNat]
  · intro j
    rw [Matrix.map_apply,h.2.2.2,map_one]

/-- Two Frobenius iterates agree as maps on the entire finite chart.
Cancelling the earlier iterate gives the same positive period for every entry. -/
theorem common_period (F : Type) [Field F] [CharP F 3] (a : Label) :
    ∃ n : ℕ, 0 < n ∧ ∀ G ∈ ternaryChart F a, ∀ i j, (G i j) ^ (3 ^ n : ℕ) = G i j := by
  letI := (finite_ternary_chart F a).fintype
  let T (n : ℕ) (G : ternaryChart F a) : ternaryChart F a :=
    ⟨G.val.map (iterateFrobenius F 3 n),ternaryChart_map G.property _⟩
  obtain ⟨m,n,lt,eq⟩ : ∃ m n, m < n ∧ T m = T n := by
    obtain ⟨i,j,ne,e⟩ := Finite.exists_ne_map_eq_of_infinite T
    rcases lt_or_gt_of_ne ne with l|l
    · exact ⟨i,j,l,e⟩
    · exact ⟨j,i,l,e.symm⟩
  refine ⟨n-m,Nat.sub_pos_of_lt lt,?_⟩
  intro G hG i j
  apply (iterateFrobenius F 3 m).injective
  rw [← iterateFrobenius_def,← iterateFrobenius_add_apply,Nat.add_sub_of_le lt.le]
  exact congrArg (fun A : ternaryChart F a => A.val i j) (congrFun eq.symm ⟨G,hG⟩)

end Sic4.SIC

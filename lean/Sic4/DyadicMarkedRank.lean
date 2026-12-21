import Mathlib.LinearAlgebra.Matrix.Rank

/-! Removing a marked coordinate from a matrix of rank at most four. -/

namespace Sic4.Dyadic

open Matrix

/-- After normalization along the marked row and column, the Schur
complement has rank at most three. The selected labels may repeat and
the row multipliers may vanish. -/
theorem marked_rank {K ι : Type} [Field K] [Fintype ι]
    (T : Matrix (Fin 16) (Fin 16) K) (hr : T.rank ≤ 4) (a : Fin 16)
    (q : K) (nq : q ≠ 0) (aa : T a a = q) (e : ι → Fin 16)
    (unit : ∀ i, T a (e i) = 1 ∧ T (e i) a = 1) (s : ι → K) :
    (Matrix.of fun i j => s i * (q * T (e i) (e j) - 1)).rank ≤ 3 := by
  let U := LinearMap.range T.mulVecLin
  let ev : (Fin 16 → K) →ₗ[K] K := LinearMap.proj a
  let W := U ⊓ LinearMap.ker ev
  have col (u : Fin 16) : T.col u ∈ U := by
    unfold U
    rw [Matrix.range_mulVecLin]
    exact Submodule.subset_span ⟨u, rfl⟩
  have strict : W < U := by
    refine lt_of_le_not_ge inf_le_left ?_
    intro h
    have hz : T a a = 0 := LinearMap.mem_ker.mp (h (col a)).2
    exact nq (aa.symm.trans hz)
  have bound : Module.finrank K W ≤ 3 :=
    Nat.le_of_lt_succ (lt_of_lt_of_le (Submodule.finrank_lt_finrank_of_lt strict) hr)
  let L : (Fin 16 → K) →ₗ[K] (ι → K) :=
    LinearMap.pi fun i => s i • (LinearMap.proj (e i) : (Fin 16 → K) →ₗ[K] K)
  let A := Matrix.of fun i j => s i * (q * T (e i) (e j) - 1)
  have image : LinearMap.range A.mulVecLin ≤ W.map L := by
    rw [Matrix.range_mulVecLin]
    apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    refine ⟨q • T.col (e j) - T.col a, ⟨U.sub_mem (U.smul_mem q (col (e j))) (col a), ?_⟩, ?_⟩
    · apply LinearMap.mem_ker.mpr
      change q * T a (e j) - T a a = 0
      rw [(unit j).1, mul_one, aa, sub_self]
    · ext i
      change s i * (q * T (e i) (e j) - T (e i) a) = s i * (q * T (e i) (e j) - 1)
      rw [(unit i).2]
  exact (Submodule.finrank_mono image).trans ((Submodule.finrank_map_le L W).trans bound)

end Sic4.Dyadic

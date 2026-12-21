import Sic4.DyadBypass
import Sic4.DyadSeparator
import Sic4.DyadCoordinates

/-! No connected family of leading dyads survives. A directed triangle
forces a direct split even before any classification of mixed pieces. -/
noncomputable section
namespace Sic4.DyadSplit
open Matrix Module PolePartition
open scoped Classical
variable {ι F : Type} [Field F] {N : Matrix ι ι F}

theorem Frame.sparse_of_no_split (f : Frame N) (ns : ¬ Splits N) :
    ∃ k, f.Sparse k := by
  have pair (i : Fin 3) (a : (f.bypass i).Nonempty) (b : (f.bypass (i+1)).Nonempty) : False := by
    rcases f.uniform_pair i a b with h|h
    · exact ns (f.split_of_uniform i a h)
    · exact ns (f.split_of_uniform (i+1) b h)
  by_cases some : ∃ k, (f.bypass k).Nonempty
  · obtain ⟨k,hk⟩ := some
    refine ⟨k,fun j ne x => ?_⟩
    by_contra hn
    have hj : (f.bypass j).Nonempty := ⟨x,left_ne_zero_of_mul hn,right_ne_zero_of_mul hn⟩
    rcases (show ∀ k j : Fin 3, j ≠ k → j = k+1 ∨ k = j+1 by decide) k j ne with e|e
    · exact pair k hk (e ▸ hj)
    · exact pair j hj (e ▸ hk)
  refine ⟨0,fun j _ x => ?_⟩
  by_contra hn
  exact some ⟨j,x,left_ne_zero_of_mul hn,right_ne_zero_of_mul hn⟩

/-- This implication only uses the two local exclusions in Restrictions,
the rank, and the triangle. -/
theorem mandatory_split [Fintype ι] [NeZero (2 : F)] (h : Restrictions N)
    (tri : PoleCycles.Triangle N) : Splits N := by
  by_contra ns
  obtain ⟨f⟩ := frame_exists h tri
  obtain ⟨k,hk⟩ := f.sparse_of_no_split ns
  exact (by decide : ¬7 ≤ 6) ((connected_lower h ns).trans (f.span_low hk))

end Sic4.DyadSplit

namespace Sic4.SIC
open IsLocalRing PoleClass PoleReduction PoleScale PoleMoments PolePartition Matrix DyadSplit Module
open scoped Classical
variable {K : Type} [Field K] {V : ValuationSubring K} {R : Reciprocal K (1/5)}
    {A : Gauge R V} {ρ : LogGroup V}

theorem StrictLeading.splits (hs : StrictLeading A ρ) (c : ℚ →+* V) :
    Splits (coreMatrix A) := by
  letI := Gauge.residue_charZero c
  exact mandatory_split (hs.restrictions c) (hs.core_triangle c)

theorem StrictLeading.mixed (hs : StrictLeading A ρ) (c : ℚ →+* V) :
    ∃ H : Set (activeRows A), MixedPlane (coreMatrix A) H ∧
      7 ≤ H.toFinset.card ∧
      ((coreMatrix A).submatrix (Subtype.val : H → activeRows A) id).rank = 2 ∧
      ((coreMatrix A).submatrix id (Subtype.val : H → activeRows A)).rank = 2 :=
  hs.plane_of_split c (hs.splits c)

/-- A single remaining local obstruction, expressed solely in terms of
the active matrix. All earlier hypotheses on the split are discharged. -/
theorem mixed_of_infinite {a : Label} (hi : (shapeChart a).Infinite) :
    ∃ (K : Type) (_ : Field K) (_ : IsAlgClosed K) (V : ValuationSubring K)
      (_ : ℚ →+* V) (R : Reciprocal K (1/5)) (A : Gauge R V) (ρ : LogGroup V),
      (∀ i, R.gram a i = 1) ∧ StrictLeading A ρ ∧
      Restrictions (coreMatrix A) ∧ PoleCycles.Triangle (coreMatrix A) ∧
      ∃ H : Set (activeRows A), MixedPlane (coreMatrix A) H ∧ 7 ≤ H.toFinset.card := by
  obtain ⟨F,hF,hcl,W,c,B,T,d,hb,hs⟩ := critical_of_infinite hi
  obtain ⟨H,m,n,_⟩ := hs.mixed c
  exact ⟨F,hF,hcl,W,c,B,T,d,hb,hs,hs.restrictions c,hs.core_triangle c,H,m,n⟩

end Sic4.SIC

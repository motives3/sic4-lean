import Sic4.AnchorOriginal
import Sic4.AnchorBlocks

/-! Charges in the order of the twelve input blocks. The degree bound
is checked on the actual unnormalized diagram for each row. -/
namespace Sic4.Anchor.Data

set_option maxHeartbeats 18000000
set_option maxRecDepth 8192

def chargeB : Fin 12 → ℤ := ![0,0,1,0,1,2,0,1,2,0,1,0]
def chargeC : Fin 12 → ℤ := ![0,-1,-2,-2,-3,-4,-3,-4,-5,-4,-5,-5]

theorem original_size : ∀ b i,
    (Graph.original (block b i) (chargeB b) (chargeC b)).length ≤ 11 := by
  intro b
  fin_cases b <;> decide +kernel

theorem normalized_size (b : Fin 12) (i : Fin (size b)) :
    (Graph.body (block b i).fill).length + (block b i).power.natAbs ≤ 11 := by
  have h := original_size b i
  simp only [Graph.original,Graph.rim,Graph.bundle,List.length_append,
    List.length_replicate] at h
  omega

open Correction Graph

noncomputable def reference (b : Fin 12) :=
  restored (block b) (chargeB b) (chargeC b)

theorem reference_covers (b : Fin 12) : covers (reference b) (tables standard b) :=
  restored_covers _ _ _

theorem reference_entry (b : Fin 12) (i : Fin (size b)) (j : BasisLabels) :
    reference b i j = ∑ l, raw standard (assign (orbitReps j) l)
      (original (block b i) (chargeB b) (chargeC b)) :=
  restored_entry _ _ _ i j (closed b i)

theorem reference_rank (b : Fin 12) :
    (parts (reference b)).rank = (parts (basisValues (block b))).rank :=
  restored_rank _ _ _

end Sic4.Anchor.Data

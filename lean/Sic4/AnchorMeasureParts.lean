import Sic4.AnchorMeasureTriangle

/-! Local verification of sums without unfolding the earlier pieces. -/
namespace Sic4.Anchor.Measure
open Columns Finset Data

variable {n : ℕ}

def partSum (f : Fin n → ℤ) (start count : ℕ) :=
  sumZ fun i : Fin count => if h : start + i.val < n then f ⟨start+i.val,h⟩ else 0

theorem append (f : Fin n → ℤ) (j k : ℕ) (u v : ℤ)
    (hu : partSum f 0 j = u) (hv : partSum f j k = v) :
    partSum f 0 (j+k) = u+v := by
  rw [← hu,← hv]
  simp [partSum,sumZ_eq,Fin.sum_univ_add]

theorem full (f : Fin n → ℤ) (z : ℤ)
    (hz : partSum f 0 n = z) : sumZ f = z := by
  rw [← hz]
  simp [partSum,sumZ_eq]

theorem value_from_parts (q : ℕ → ℤ) (b : Fin 12) (i : Fin (Pivots.extra b)) (z : ℤ)
    (sym : ∀ r s, request b r s = request b s r)
    (hz : partSum (stripe q b i) 0 (size b) = z) :
    z = total q b i :=
  (full _ _ hz).symm.trans (stripe_sum q b i sym)

end Sic4.Anchor.Measure

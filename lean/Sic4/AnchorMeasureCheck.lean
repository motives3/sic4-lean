import Sic4.AnchorMeasureParts
import Sic4.AnchorMeasureSize
import Sic4.AnchorMeasureMask
import Sic4.AnchorMeasureA
import Sic4.AnchorMeasureParam
import Sic4.AnchorDiagonal

/-! A packed test on 539 coordinates at once. The measurement table
and parameter digits in this implication have both been verified. -/
namespace Sic4.Anchor.Measure
open Data

set_option maxHeartbeats 2900000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

def target (b : Fin 12) (i : Fin (Pivots.extra b)) : ℤ :=
  a416 (Diag.number ⟨b,i⟩) * (4320*2^224)

def checked (q : ℕ → ℤ) (b : Fin 12) (i : Fin (Pivots.extra b)) : Prop :=
  good (Columns.sumZ (stripe q b i) - target b i)

instance (q b i) : Decidable (checked q b i) := by unfold checked; infer_instance

theorem packed_check (q : ℕ → ℤ) (hq : ∀ t, t < 16384 → q t = code param416 t)
    (b : Fin 12) (i : Fin (Pivots.extra b))
    (sym : ∀ r s, request b r s = request b s r)
    (h : checked q b i) (a : Fin 539) :
    |diagNumerator b i a - DiagDigits.A (Diag.number ⟨b,i⟩) a * (4320*2^224)| ≤
      4320*2^223 := by
  apply shrink _ _ (measure_size b i) _ h a
  exact diff_ok _ b i ((stripe_sum q b i sym).trans
    (total_ok param416 param416_ok q hq b i)) a416 a416_ok

theorem checked_from_parts (q : ℕ → ℤ) (b : Fin 12) (i : Fin (Pivots.extra b))
    (z : ℤ) (parts : partSum (stripe q b i) 0 (size b) = z)
    (mask : good (z - target b i)) : checked q b i := by
  rw [checked, full _ z parts]
  exact mask

end Sic4.Anchor.Measure

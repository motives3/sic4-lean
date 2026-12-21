import Sic4.AnchorDiagTrunc
import Sic4.AnchorDiagIndex
import Sic4.AnchorDiagDigitsData

/-! All proposed measurements in a kernel column can be compared at
once. A row is stored in radix 2^416, with signed coefficients. -/
namespace Sic4.Anchor.Measure
open Data Finset Columns

set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

def code (p : Fin 539 → ℤ) (t : ℕ) :=
  let z := rowNumber t
  let row := Data.decode z
  q80 row.rad * ((4320 / row.den : ℕ) : ℤ) * folded p z

def weight (b : Fin 12) (i : Fin (Pivots.extra b)) (r : Fin (size b)) : ℤ :=
  Pivots.Y b r i * 2^(Pivots.shift b r)

def total (q : ℕ → ℤ) (b : Fin 12) (i : Fin (Pivots.extra b)) :=
  sumZ fun r => weight b i r * sumZ fun s => weight b i s * q (request b r s)

def rowValue (t : ℕ) (a : Fin 539) : ℤ :=
  let row := Data.decode (rowNumber t)
  q80 row.rad * ((4320 / row.den : ℕ) : ℤ) * row.dot parameter a

theorem code_ok (p : Fin 539 → ℤ) (hp : ∀ i, p i = join (parameter i)) (t : ℕ) :
    code p t = join (rowValue t) := by
  simp only [code,rowValue,folded_eq,hp,join,Round.Row.dot,mul_sum,sum_mul,mul_assoc]
  exact sum_comm

theorem by_weight (b : Fin 12) (i : Fin (Pivots.extra b)) (r s : Fin (size b))
    (a : Fin 539) : weight b i r * (weight b i s * rowValue (request b r s) a) =
      diagTerm b i a r s := by
  simp only [weight,rowValue,diagTerm,rationalRows,pow_add]
  ring

theorem total_ok (p : Fin 539 → ℤ) (hp : ∀ i, p i = join (parameter i))
    (q : ℕ → ℤ) (hq : ∀ t, t < 16384 → q t = code p t)
    (b : Fin 12) (i : Fin (Pivots.extra b)) :
    total q b i = join (diagNumerator b i) := by
  have r (u v : Fin (size b)) : q (request b u v) =
      join (rowValue (request b u v)) :=
    (hq _ (Nat.mod_lt _ (by decide : 0 < 16384))).trans (code_ok p hp _)
  simp only [total,sumZ_eq,r,join,diagNumerator,mul_sum,sum_mul,
    ← mul_assoc,← by_weight]
  rw [sum_comm (f:=fun a u => ∑ s, weight b i u * weight b i s *
    rowValue (request b u s) a * base ^ a.val)]
  exact sum_congr rfl fun u _ => sum_comm

theorem diff_ok (z : ℤ) (b : Fin 12) (i : Fin (Pivots.extra b))
    (h : z = join (diagNumerator b i)) (a : Fin 637 → ℤ)
    (ha : ∀ j, a j = join (fun t => DiagDigits.A j t)) :
    z - a (Diag.number ⟨b,i⟩) * (4320*2^224) =
      join (fun t => diagNumerator b i t - DiagDigits.A (Diag.number ⟨b,i⟩) t * (4320*2^224)) := by
  simp only [h,ha,join,sub_mul,sum_sub_distrib,sum_mul]
  congr 1
  exact sum_congr rfl fun _ _ => by ring

end Sic4.Anchor.Measure

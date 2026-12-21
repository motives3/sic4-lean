import Sic4.AnchorMeasureBank0
import Sic4.AnchorMeasureBank1
import Sic4.AnchorMeasureBank2
import Sic4.AnchorMeasureBank3
import Sic4.AnchorMeasureBank4
import Sic4.AnchorMeasureBank5
import Sic4.AnchorMeasureBank6
import Sic4.AnchorMeasureBank7
import Sic4.AnchorMeasureBank8
import Sic4.AnchorMeasureBank9
import Sic4.AnchorMeasureBank10
import Sic4.AnchorMeasureBank11
import Sic4.AnchorMeasureParam
import Sic4.AnchorMeasureTriangle

/-! Indexed access to the shared query table, including the zero
default for unused selector values. -/
namespace Sic4.Anchor.Measure
open Data Columns

set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

def lookup (t : ℕ) : ℤ :=
  match t / 1024 with
  | 0 => cache0 (t%1024)
  | 1 => cache1 (t%1024)
  | 2 => cache2 (t%1024)
  | 3 => cache3 (t%1024)
  | 4 => cache4 (t%1024)
  | 5 => cache5 (t%1024)
  | 6 => cache6 (t%1024)
  | 7 => cache7 (t%1024)
  | 8 => cache8 (t%1024)
  | 9 => cache9 (t%1024)
  | 10 => cache10 (t%1024)
  | 11 => cache11 (t%1024)
  | _ => 0

private theorem past {α : Type} (L : List α) (x : α) (i : ℕ)
    (h : L.length ≤ i) : L.getD i x = x := by
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_none_iff.mpr h,Option.getD_none]

private theorem code_empty (t : ℕ) (h : 12288 ≤ t) : code param416 t = 0 := by
  have eq : rowNumber t = 0 := by
    unfold rowNumber
    rw [past _ [] (t / 128)]
    · exact past _ _ _ (Nat.zero_le _)
    · change 93 ≤ t / 128
      omega
  unfold code
  rw [eq]
  simp only [folded, accumulate, mul_zero]

theorem lookup_ok (t : ℕ) (h : t < 16384) : lookup t = code param416 t := by
  have a : t / 1024 < 16 := by omega
  have lt : t % 1024 < 1024 := by omega
  unfold lookup
  interval_cases b : t / 1024
  · have q : t = 1024*0 + t%1024 := by omega
    exact (cached0 _ lt).trans (congrArg (code param416) q.symm)
  · have q : t = 1024*1 + t%1024 := by omega
    exact (cached1 _ lt).trans (congrArg (code param416) q.symm)
  · have q : t = 1024*2 + t%1024 := by omega
    exact (cached2 _ lt).trans (congrArg (code param416) q.symm)
  · have q : t = 1024*3 + t%1024 := by omega
    exact (cached3 _ lt).trans (congrArg (code param416) q.symm)
  · have q : t = 1024*4 + t%1024 := by omega
    exact (cached4 _ lt).trans (congrArg (code param416) q.symm)
  · have q : t = 1024*5 + t%1024 := by omega
    exact (cached5 _ lt).trans (congrArg (code param416) q.symm)
  · have q : t = 1024*6 + t%1024 := by omega
    exact (cached6 _ lt).trans (congrArg (code param416) q.symm)
  · have q : t = 1024*7 + t%1024 := by omega
    exact (cached7 _ lt).trans (congrArg (code param416) q.symm)
  · have q : t = 1024*8 + t%1024 := by omega
    exact (cached8 _ lt).trans (congrArg (code param416) q.symm)
  · have q : t = 1024*9 + t%1024 := by omega
    exact (cached9 _ lt).trans (congrArg (code param416) q.symm)
  · have q : t = 1024*10 + t%1024 := by omega
    exact (cached10 _ lt).trans (congrArg (code param416) q.symm)
  · have q : t = 1024*11 + t%1024 := by omega
    exact (cached11 _ lt).trans (congrArg (code param416) q.symm)
  · exact (code_empty t (by omega)).symm
  · exact (code_empty t (by omega)).symm
  · exact (code_empty t (by omega)).symm
  · exact (code_empty t (by omega)).symm

theorem lookup_total (b : Fin 12) (i : Fin (Pivots.extra b)) :
    total lookup b i = join (diagNumerator b i) :=
  total_ok param416 param416_ok lookup lookup_ok b i

end Sic4.Anchor.Measure

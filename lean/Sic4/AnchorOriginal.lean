import Sic4.AnchorRestore
import Sic4.AnchorClosed

/-! Ungauging a charged diagram without expanding the degree of the
edge product. Only boundary edges between distinct labels are cancelled.
All auxiliary labels are still summed freely. -/
noncomputable section
namespace Sic4.Anchor.Graph

open Finset
open scoped Classical

variable {V : Type}

def original (d : Diagram) (y z : ℤ) : Arcs (Fin 3 ⊕ Aux d.fill) :=
  body d.fill ++ rim _ (towardB d - y) (towardC d - z) d.power

def raw (S : SIC) (l : V → Label) (E : Arcs V) : ℂ :=
  (E.map (fun e => edge S (l e.1) (l e.2))).prod

variable (S : SIC)

theorem raw_append (l : V → Label) (E F : Arcs V) :
    raw S l (E ++ F) = raw S l E * raw S l F := by
  simp only [raw,List.map_append,List.prod_append]

theorem raw_term (l : V → Label) (E : Arcs V) :
    raw S l E = (Real.sqrt 5 : ℂ)^E.length * term S l E := by
  induction E with
  | nil => simp [raw]
  | cons e E ih =>
    obtain ⟨i,j⟩ := e
    change edge S (l i) (l j) * raw S l E =
      (Real.sqrt 5 : ℂ)^(E.length+1) * (Flow.g S (l i) (l j) * term S l E)
    rw [ih,edge,pow_succ]
    ring

theorem raw_bundle (l : V → Label) (a b : V) (ne : l a ≠ l b) (w : ℤ) :
    raw S l (bundle a b w) = edge S (l a) (l b) ^ w := by
  unfold bundle
  split
  · rename_i h
    simp only [raw,List.map_replicate,List.prod_replicate,← zpow_natCast,
      Int.natCast_natAbs,abs_of_nonneg h]
  · rename_i h
    have e : edge S (l b) (l a) = (edge S (l a) (l b))⁻¹ :=
      (inv_eq_of_mul_eq_one_right (edge_cancel S ne)).symm
    simp only [raw,List.map_replicate,List.prod_replicate,e,← zpow_natCast,
      Int.natCast_natAbs,abs_of_neg (not_le.mp h),inv_zpow,zpow_neg,inv_inv]

variable (p : Triple)

theorem raw_rim (l : V → Label) (x y z : ℤ) :
    raw S (assign p l) (rim _ x y z) =
      edge S p.a p.b ^ x * edge S p.a p.c ^ y * edge S p.b p.c ^ z := by
  rw [rim,raw_append,raw_append,raw_bundle S _ _ _ p.ab,raw_bundle S _ _ _ p.ac,
    raw_bundle S _ _ _ p.bc]
  rfl

theorem raw_original (d : Diagram) (y z : ℤ) (l : Aux d.fill → Label) :
    raw S (assign p l) (original d y z) =
      raw S (assign p l) (original d 0 0) *
        (edge S p.a p.b ^ (-y) * edge S p.a p.c ^ (-z)) := by
  have ab := left_ne_zero_of_mul_eq_one (edge_cancel S p.ab)
  have ac := left_ne_zero_of_mul_eq_one (edge_cancel S p.ac)
  simp only [original,raw_append,raw_rim,sub_eq_add_neg,neg_zero,add_zero,
    zpow_add₀ ab,zpow_add₀ ac]
  ring

theorem raw_zero (d : Diagram) (h : valid d) (l : Aux d.fill → Label) :
    raw S (assign p l) (original d 0 0) =
      mono S p.a (assign p l) (body d.fill) * tau S p ^ d.power := by
  have bal : Balanced (original d 0 0) := by simpa [original,valid] using h
  rw [raw_term,← cancel_gauge S p.a _ _ bal,original,mono_append,rim_val]

theorem original_value (d : Diagram) (y z : ℤ) (h : valid d) :
    (∑ l, raw S (assign p l) (original d y z)) =
      d.val S p * (edge S p.a p.b ^ (-y) * edge S p.a p.c ^ (-z)) := by
  simp only [raw_original,raw_zero S p d h,← sum_mul,Diagram.val]
  congr 2
  exact body_val S p d.fill

end Sic4.Anchor.Graph

namespace Sic4.Anchor.Correction
open Graph Link.WalshCheck

variable {n : ℕ}

theorem restored_entry (d : Rows n) (y z : ℤ) (i : Fin n) (j : BasisLabels)
    (h : valid (d i)) :
    restored d y z i j =
      ∑ l, raw standard (assign (orbitReps j) l) (original (d i) y z) :=
  (original_value standard (orbitReps j) (d i) y z h).symm

/-- Extract a real or imaginary constraint from an encoded complex table. -/
def component (X : Matrix (Fin n) BasisLabels C) (k : BasisLabels ⊕ BasisLabels)
    (i : Fin n) : R :=
  Sum.elim (fun j => (X i j).1) (fun j => (X i j).2) k

theorem component_eq {V : Matrix (Fin n) BasisLabels ℂ}
    (X : Matrix (Fin n) BasisLabels C)
    (entries : ∀ i j, evalC (X i j) = 4^11 * V i j)
    (k : BasisLabels ⊕ BasisLabels) (i : Fin n) :
    parts V k i = evalR (component X k i) / 4^11 := by
  apply (eq_div_iff (by norm_num : (4 : ℝ)^11 ≠ 0)).mpr
  cases k with
  | inl j =>
    have e := congrArg Complex.re (entries i j)
    rw [show (4 : ℂ)^11 = (((4 : ℝ)^11 : ℝ) : ℂ) by push_cast; rfl,
      Complex.re_ofReal_mul] at e
    rw [mul_comm]
    exact e.symm
  | inr j =>
    have e := congrArg Complex.im (entries i j)
    rw [show (4 : ℂ)^11 = (((4 : ℝ)^11 : ℝ) : ℂ) by push_cast; rfl,
      Complex.im_ofReal_mul] at e
    rw [mul_comm]
    exact e.symm

variable {J T : Type*} [Fintype T] [DecidableEq T] [Fintype J]
    {D : Fin n → ℤ} {Y : Fin n → J → ℤ}

/-- An integral table evaluated on the original, charged diagrams supplies
the row identities for the reference kernel correction. -/
def PivotData.ofTable (e : PivotData T D Y) (d : Rows n) (y z : ℤ)
    (rk : (parts (basisValues d)).rank ≤ Fintype.card T)
    (X : Matrix (Fin n) BasisLabels C)
    (entries : ∀ i j, evalC (X i j) = 4^11 * restored d y z i j)
    (sel : ∀ r i, e.c r i = component X (e.row r) i) :
    KernelCheck T (restored d y z) (values d standard) D Y :=
  e.toKernel d y z rk fun r i => by rw [sel,component_eq X entries]

end Sic4.Anchor.Correction

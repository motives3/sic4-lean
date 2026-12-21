import Mathlib.Data.Real.Archimedean
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Abel
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
Critical arcs at a pole. Walk weights are already shifted by a prospective
maximum mean. Summing endpoint potentials avoids division in the value group.
-/

namespace Sic4.PoleCycles

open Finset Matrix

variable {ι Γ : Type} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]

/-- A walk of weight x. Empty walks are included. -/
inductive Walk (w : ι → ι → Γ) : ι → ι → Γ → Prop
  | nil (i) : Walk w i i 0
  | edge (i j) : Walk w i j (w i j)
  | join {i j k x y} : Walk w i j x → Walk w j k y → Walk w i k (x + y)

def Bounded (w : ι → ι → Γ) : Prop :=
  ∀ ⦃i x⦄, Walk w i i x → x ≤ 0

def Critical (w : ι → ι → Γ) (i j : ι) : Prop :=
  ∃ x, Walk w j i x ∧ w i j + x = 0

variable {w : ι → ι → Γ}

/-- Floyd-Warshall elimination, retaining witnesses for every new weight. -/
private theorem closureOn (h : Bounded w) (s : Finset ι) :
    ∃ d : ι → ι → Γ, (∀ i j, Walk w i j (d i j)) ∧ (∀ i, d i i = 0) ∧
      (∀ i j, w i j ≤ d i j) ∧ ∀ k ∈ s, ∀ i j, d i k + d k j ≤ d i j := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨fun i j => if i = j then 0 else w i j, ?_, ?_, ?_, by simp⟩
    · intro i j
      dsimp only
      split
      · subst j; exact .nil _
      · exact .edge _ _
    · simp
    · intro i j
      dsimp only
      split
      · subst j; exact h (.edge _ _)
      · exact le_rfl
  | @insert t s _ ih =>
    obtain ⟨d, dw, dz, dl, dt⟩ := ih
    let e := fun i j => max (d i j) (d i t + d t j)
    have loop (i) : d i t + d t i ≤ 0 := h (.join (dw i t) (dw t i))
    refine ⟨e, ?_, ?_, fun i j => (dl i j).trans (le_max_left _ _), ?_⟩
    · intro i j
      dsimp [e]
      rcases le_total (d i j) (d i t + d t j) with hh | hh
      · rw [max_eq_right hh]
        exact .join (dw i t) (dw t j)
      · rw [max_eq_left hh]
        exact dw i j
    · intro i
      exact (max_eq_left ((loop i).trans_eq (dz i).symm)).trans (dz i)
    intro k hk i j
    rcases mem_insert.mp hk with rfl | hk
    · simp [e, dz]
    dsimp [e]
    rw [← max_add_add_right, ← max_add_add_left, ← max_add_add_left]
    refine max_le (max_le ?_ ?_) (max_le ?_ ?_)
    · exact (dt k hk i j).trans (le_max_left _ _)
    · rw [← add_assoc]
      exact (add_le_add_right (dt k hk i t) _).trans (le_max_right _ _)
    · rw [add_assoc]
      exact (add_le_add_left (dt k hk t j) _).trans (le_max_right _ _)
    · calc
        _ = d i t + d t j + (d t k + d k t) := by abel
        _ ≤ d i t + d t j := add_le_of_nonpos_right (h (.join (dw t k) (dw k t)))
        _ ≤ _ := le_max_right _ _

/-- A potential bounds the weight of every walk by its endpoint difference. -/
theorem Walk.le {p : ι → Γ} (hp : ∀ i j, p i + w i j ≤ p j)
    {i j : ι} {x : Γ} (a : Walk w i j x) : p i + x ≤ p j := by
  induction a with
  | nil => simp
  | edge i j => exact hp i j
  | join _ _ h₁ h₂ =>
    rw [← add_assoc]
    exact (add_le_add_right h₁ _).trans h₂

/-- All potentials are tight on an arc that admits a closing walk of zero total weight. -/
theorem Critical.tight {p : ι → Γ} (hp : ∀ i j, p i + w i j ≤ p j)
    {i j : ι} (a : Critical w i j) : p i + w i j = p j := by
  obtain ⟨x, hx, he⟩ := a
  refine le_antisymm (hp i j) ?_
  have hh : p j + x ≤ p i + w i j + x := by
    rw [add_assoc, he, add_zero]
    exact hx.le hp
  exact le_of_add_le_add_right hh

variable [Fintype ι]

/-- Multiplying weights by the number of vertices permits a strict gauge
with values in the original ordered group. -/
theorem strictGauge (h : Bounded w) :
    ∃ p : ι → Γ, (∀ i j, p i + Fintype.card ι • w i j ≤ p j) ∧
      ∀ i j, p i + Fintype.card ι • w i j = p j ↔ Critical w i j := by
  obtain ⟨d, dw, dz, dl, dt⟩ := closureOn h univ
  have hp (k i j : ι) : d k i + w i j ≤ d k j :=
    (add_le_add_left (dl i j) _).trans (dt i (mem_univ i) k j)
  let p := fun i => ∑ k, d k i
  have total (i j : ι) :
      p i + Fintype.card ι • w i j - p j = ∑ k, (d k i + w i j - d k j) := by
    simp [p, sum_sub_distrib, sum_add_distrib]
  refine ⟨p, ?_, ?_⟩
  · intro i j
    rw [← sub_nonpos, total]
    exact sum_nonpos fun k _ => sub_nonpos.mpr (hp k i j)
  intro i j
  rw [← sub_eq_zero, total,
      sum_eq_zero_iff_of_nonpos (fun k _ => sub_nonpos.mpr (hp k i j))]
  constructor
  · intro he
    have hu := he j (mem_univ _)
    rw [dz, sub_zero, add_comm] at hu
    exact ⟨d j i, dw _ _, hu⟩
  · intro hc k _
    exact sub_eq_zero.mpr (hc.tight (hp k))


omit [Fintype ι] [LinearOrder Γ] [IsOrderedAddMonoid Γ] in
theorem Walk.front {i j : ι} {x : Γ} (a : Walk w i j x) :
    (i = j ∧ x = 0) ∨ ∃ k y, Walk w k j y ∧ x = w i k + y := by
  induction a with
  | nil => exact .inl ⟨rfl, rfl⟩
  | edge i j => exact .inr ⟨j, 0, .nil _, (add_zero _).symm⟩
  | join a b ha hb =>
    rcases ha with ⟨rfl, rfl⟩ | ⟨k, y, hy, hx⟩
    · rw [zero_add]; exact hb
    · exact .inr ⟨k, _, .join hy b, by rw [hx, add_assoc]⟩

omit [Fintype ι] [LinearOrder Γ] [IsOrderedAddMonoid Γ] in
theorem Walk.back {i j : ι} {x : Γ} (a : Walk w i j x) :
    (i = j ∧ x = 0) ∨ ∃ k y, Walk w i k y ∧ x = y + w k j := by
  induction a with
  | nil => exact .inl ⟨rfl, rfl⟩
  | edge i j => exact .inr ⟨i, 0, .nil _, (zero_add _).symm⟩
  | join a b ha hb =>
    rcases hb with ⟨rfl, rfl⟩ | ⟨k, y, hy, hx⟩
    · rw [add_zero]; exact ha
    · exact .inr ⟨k, _, .join a hy, by rw [hx, add_assoc]⟩

omit [Fintype ι] in
theorem Critical.oriented (h : Bounded w) (neg : ∀ i j, w i j + w j i < 0)
    {i j : ι} (a : Critical w i j) : ¬ Critical w j i := by
  rintro ⟨y, hy, e₂⟩
  obtain ⟨x, hx, e₁⟩ := a
  have hh : w i j + w j i + (x + y) < 0 :=
    add_neg_of_neg_of_nonpos (neg i j) (h (.join hx hy))
  rw [add_add_add_comm, e₁, e₂, add_zero] at hh
  exact lt_irrefl _ hh

omit [Fintype ι] in
theorem Critical.extend (h : Bounded w) (neg : ∀ i j, w i j + w j i < 0)
    {i j : ι} (a : Critical w i j) : (∃ k, Critical w j k) ∧ (∃ k, Critical w k i) := by
  have hn : i ≠ j := by
    intro he; subst j; exact a.oriented h neg a
  obtain ⟨x, hx, he⟩ := a
  constructor
  · obtain ⟨k, y, hy, rfl⟩ := hx.front.resolve_left (fun u => hn u.1.symm)
    exact ⟨k, _, .join hy (.edge _ _), by rw [← add_assoc, add_comm _ (w i j), he]⟩
  · obtain ⟨k, y, hy, rfl⟩ := hx.back.resolve_left (fun u => hn u.1.symm)
    exact ⟨k, _, .join (.edge _ _) hy, by rw [add_comm, add_assoc, he]⟩

/-- An active label has a critical outgoing arc. All other labels have zero
row and zero column in any leading matrix with this strict support. -/
def Active (w : ι → ι → Γ) := {i | ∃ j, Critical w i j}

omit [Fintype ι] in
theorem active_iff (h : Bounded w) (neg : ∀ i j, w i j + w j i < 0) (i : ι) :
    i ∈ Active w ↔ ∃ k, Critical w k i := by
  constructor
  · rintro ⟨_, ha⟩
    exact (ha.extend h neg).2
  · rintro ⟨_, ha⟩
    exact (ha.extend h neg).1

omit [Fintype ι] in
/-- A nonzero triangle weight forces a positive shift bounding all cycles,
in either orientation. -/
theorem triangle_shift_pos {v : ι → ι → Γ} (skew : ∀ i j, v j i = -v i j)
    {ρ : Γ} (h : Bounded (fun i j => v i j - ρ)) {a b c : ι}
    (ht : v a b + v b c + v c a ≠ 0) : 0 < ρ := by
  by_contra! hr
  have aux (i j k : ι) : v i j + v j k + v k i ≤ 0 := by
    have le (r t : ι) : v r t ≤ v r t - ρ := by
      rw [sub_eq_add_neg]
      exact le_add_of_nonneg_right (neg_nonneg.mpr hr)
    exact (add_le_add (add_le_add (le i j) (le j k)) (le k i)).trans
      (h (.join (.join (.edge _ _) (.edge _ _)) (.edge _ _)))
  have hb := aux a c b
  rw [skew c a, skew b c, skew a b, ← neg_add, ← neg_add] at hb
  exact ht (le_antisymm (aux a b c) (by
    rw [add_comm (v c a + v b c), add_comm (v c a), ← add_assoc] at hb
    exact neg_nonpos.mp hb))

omit [Fintype ι] in
/-- The shifted weights have no nonnegative opposite pair. -/
theorem shifted_negative {v : ι → ι → Γ} (skew : ∀ i j, v j i = -v i j)
    {ρ : Γ} (hρ : 0 < ρ) (i j : ι) : (v i j - ρ) + (v j i - ρ) < 0 := by
  rw [skew i j, sub_add_sub_comm, add_neg_cancel, zero_sub]
  exact neg_neg_of_pos (add_pos hρ hρ)



omit [Fintype ι] in
/-- A potential controls every closed walk. -/
theorem bounded_of_potential {p : ι → Γ}
    (hp : ∀ i j, p i + w i j ≤ p j) : Bounded w := by
  intro i x a
  exact (add_le_iff_nonpos_right _).mp (a.le hp)

/-- Minimality among upper bounds after integral rescaling. This comparison
does not require a divisible value group. -/
def LeastMean (v : ι → ι → Γ) (ρ : Γ) : Prop :=
  ∀ n : ℕ, 0 < n → ∀ δ : Γ, Bounded (fun i j => n • v i j - δ) → n • ρ ≤ δ

/-- At the least cycle bound there is necessarily a nonempty tight cycle.
Otherwise all edges in the strict gauge have negative slack bounded away
from zero, and this finite margin lowers the bound. -/
theorem critical_of_least [Nonempty ι] {v : ι → ι → Γ} {ρ : Γ}
    (h : Bounded (fun i j => v i j - ρ)) (least : LeastMean v ρ) :
    ∃ i j, Critical (fun i j => v i j - ρ) i j := by
  obtain ⟨p, hp, tight⟩ := strictGauge h
  let n := Fintype.card ι
  let f := fun u : ι × ι => p u.1 + n • v u.1 u.2 - p u.2
  obtain ⟨u, _, hu⟩ := Finset.exists_max_image (univ : Finset (ι × ι)) f univ_nonempty
  have ht (i j) : p i + (n • v i j - f u) ≤ p j := by
    have hh : p i + n • v i j - p j ≤ f u := hu (i,j) (mem_univ _)
    rw [← add_sub_assoc, sub_le_iff_le_add, add_comm (p j)]
    exact sub_le_iff_le_add.mp hh
  have lo : n • ρ ≤ f u := least n Fintype.card_pos _ (bounded_of_potential ht)
  have hi : p u.1 + n • (v u.1 u.2 - ρ) ≤ p u.2 := hp u.1 u.2
  refine ⟨u.1, u.2, (tight u.1 u.2).mp (le_antisymm hi ?_)⟩
  rw [nsmul_sub, ← add_sub_assoc, le_sub_iff_add_le, add_comm]
  exact le_sub_iff_add_le.mp lo

section Leading

variable {𝕜 : Type} [Field 𝕜] {N : Matrix ι ι 𝕜}

def Triangle (N : Matrix ι ι 𝕜) : Prop :=
  ∃ a b c, N a b ≠ 0 ∧ N b c ≠ 0 ∧ N c a ≠ 0

def Quadrangle (N : Matrix ι ι 𝕜) : Prop :=
  ∃ a b c d, N a b ≠ 0 ∧ N b c ≠ 0 ∧ N c d ≠ 0 ∧ N d a ≠ 0

private theorem minor_zero (hr : N.rank ≤ 4) (r c : Fin 5 → ι) :
    (N.submatrix r c).det = 0 := by
  have h₁ := Matrix.rank_submatrix_le r (Equiv.refl ι) N
  have h₂ := Matrix.rank_submatrix_le c (Equiv.refl (Fin 5)) (N.submatrix r (Equiv.refl ι))ᵀ
  rw [Matrix.rank_transpose] at h₂
  have h₃ : (N.submatrix r c)ᵀ.rank ≤ 4 := h₂.trans (h₁.trans hr)
  rw [Matrix.rank_transpose] at h₃
  by_contra he
  have hu : IsUnit (N.submatrix r c) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr he)
  rw [Matrix.rank_of_isUnit _ hu, Fintype.card_fin] at h₃
  exact (by decide : ¬ 5 ≤ 4) h₃

/-- Five successive nonzero entries force a triangle or quadrangle. Otherwise
the rows and shifted columns of the walk give a nonsingular triangular minor. -/
theorem shortCycle (hr : N.rank ≤ 4) (oriented : ∀ ⦃i j⦄, N i j ≠ 0 → N j i = 0)
    {a b c d e f : ι} (ab : N a b ≠ 0) (bc : N b c ≠ 0) (cd : N c d ≠ 0)
    (de : N d e ≠ 0) (ef : N e f ≠ 0) : Triangle N ∨ Quadrangle N := by
  by_contra hn
  have diag (i) : N i i = 0 := by
    by_contra hi
    exact hi (oriented hi)
  have no3 {i j k} (h : N i j ≠ 0) (g : N j k ≠ 0) : N k i = 0 := by
    by_contra he
    exact hn (.inl ⟨i,j,k,h,g,he⟩)
  have no4 {i j k l} (h : N i j ≠ 0) (g : N j k ≠ 0) (t : N k l ≠ 0) : N l i = 0 := by
    by_contra he
    exact hn (.inr ⟨i,j,k,l,h,g,t,he⟩)
  let r : Fin 5 → ι := ![a,b,c,d,e]
  let s : Fin 5 → ι := ![b,c,d,e,f]
  have tr : (N.submatrix r s).BlockTriangular id := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first
      | exact False.elim (not_lt_of_ge (by decide) hij)
      | exact diag _
      | exact oriented bc
      | exact oriented cd
      | exact oriented de
      | exact no3 bc cd
      | exact no3 cd de
      | exact no4 bc cd de
  have ne : ∀ i ∈ (univ : Finset (Fin 5)), (N.submatrix r s) i i ≠ 0 := by
    intro i _
    fin_cases i <;> first | exact ab | exact bc | exact cd | exact de | exact ef
  have hz := minor_zero hr r s
  rw [Matrix.det_of_upperTriangular tr] at hz
  exact (Finset.prod_ne_zero_iff.mpr ne) hz

omit [Fintype ι] in
/-- The active submatrix retains every tight edge and has no zero row or column. -/
theorem activeSupport (h : Bounded w) (neg : ∀ i j, w i j + w j i < 0)
    (support : ∀ i j, N i j ≠ 0 ↔ Critical w i j) :
    (∀ i : Active w, ∃ j : Active w, N i j ≠ 0) ∧
    (∀ j : Active w, ∃ i : Active w, N i j ≠ 0) ∧
    (∀ i j, N i j ≠ 0 → i ∈ Active w ∧ j ∈ Active w ∧ N j i = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i
    obtain ⟨j, hj⟩ := i.property
    exact ⟨⟨j, (hj.extend h neg).1⟩, (support _ _).mpr hj⟩
  · intro j
    obtain ⟨i, hi⟩ := (active_iff h neg j).mp j.property
    exact ⟨⟨i, j, hi⟩, (support _ _).mpr hi⟩
  intro i j e
  have he := (support _ _).mp e
  refine ⟨⟨j, he⟩, (he.extend h neg).1, ?_⟩
  by_contra rev
  exact he.oriented h neg ((support _ _).mp rev)


/-- The nonzero triangle can have either sign. The shift is assumed to be a
cycle mean attained by a nonempty closed walk and to bound all cycle means.
The leading coefficients are arbitrary, subject to strict support and rank. -/
theorem triangleToLeading {v : ι → ι → Γ}
    (skew : ∀ i j, v j i = -v i j) {a b c : ι} (ht : v a b + v b c + v c a ≠ 0)
    {ρ : Γ} (h : Bounded (fun i j => v i j - ρ))
    (attained : ∃ i j, Critical (fun i j => v i j - ρ) i j) :
    0 < ρ ∧ ∃ p : ι → Γ,
      (∀ i j, p i + Fintype.card ι • (v i j - ρ) ≤ p j) ∧
      (∀ i j, p i + Fintype.card ι • (v i j - ρ) = p j ↔ Critical (fun i j => v i j - ρ) i j) ∧
      ∀ N : Matrix ι ι 𝕜, N.rank ≤ 4 →
        (∀ i j, N i j ≠ 0 ↔ p i + Fintype.card ι • (v i j - ρ) = p j) →
        (∀ i j, N i j ≠ 0 → N j i = 0) ∧
        (∀ i, (∃ j, N i j ≠ 0) ↔ ∃ k, N k i ≠ 0) ∧
        (Triangle N ∨ (¬ Triangle N ∧ Quadrangle N)) := by
  have pos := triangle_shift_pos skew h ht
  have neg := shifted_negative skew pos
  obtain ⟨p, hp, tight⟩ := strictGauge h
  refine ⟨pos, p, hp, tight, ?_⟩
  intro L hr hs
  have sp (i j) := (hs i j).trans (tight i j)
  obtain ⟨out, _, ho⟩ := activeSupport h neg sp
  have ori (i j) (e : L i j ≠ 0) := (ho i j e).2.2
  refine ⟨ori, ?_, ?_⟩
  · intro i
    simp only [sp]
    exact active_iff h neg i
  · obtain ⟨i, j, he⟩ := attained
    let x : Active (fun i j => v i j - ρ) := ⟨i, j, he⟩
    obtain ⟨y, xy⟩ := out x
    obtain ⟨z, yz⟩ := out y
    obtain ⟨r, zr⟩ := out z
    obtain ⟨s, rs⟩ := out r
    obtain ⟨t, st⟩ := out s
    by_cases tri : Triangle L
    · exact .inl tri
    exact .inr ⟨tri, (shortCycle hr ori xy yz zr rs st).resolve_left tri⟩

end Leading


section RealBound

variable {v : ι → ι → ℝ}

omit [Fintype ι] in
private theorem shift_walk {i j : ι} {ρ x : ℝ} (a : Walk (fun i j => v i j - ρ) i j x) :
    ∃ n : ℝ, 0 ≤ n ∧ ∀ t : ℝ, Walk (fun i j => v i j - t) i j (x + n * (ρ - t)) := by
  induction a with
  | nil => exact ⟨0, le_rfl, fun t => by simpa using
      (Walk.nil (w := fun i j => v i j - t) _)⟩
  | edge i j =>
    refine ⟨1, zero_le_one, ?_⟩
    intro t
    rw [one_mul, sub_add_sub_cancel]
    exact .edge _ _
  | @join i j k x y _ _ hx hy =>
    obtain ⟨m, hm, em⟩ := hx
    obtain ⟨n, hn, en⟩ := hy
    refine ⟨m+n, add_nonneg hm hn, ?_⟩
    intro t
    rw [add_mul, add_add_add_comm]
    exact .join (em t) (en t)

omit [Fintype ι] in
private theorem scale_walk {i j : ι} {x : ℝ} (a : Walk v i j x) (r : ℝ) :
    Walk (fun i j => r * v i j) i j (r * x) := by
  induction a with
  | nil => rw [mul_zero]; exact .nil _
  | edge => exact .edge _ _
  | join _ _ hx hy => rw [mul_add]; exact .join hx hy

/-- For real weights a maximum cycle mean always exists and is attained.
No choice of a particular simple cycle or a denominator is needed. -/
theorem realMaximum [Nonempty ι] (v : ι → ι → ℝ) :
    ∃ ρ : ℝ, Bounded (fun i j => v i j - ρ) ∧
      ∃ i j, Critical (fun i j => v i j - ρ) i j := by
  let S := {t : ℝ | Bounded (fun i j => v i j - t)}
  obtain ⟨u, _, hu⟩ := Finset.exists_max_image (univ : Finset (ι × ι))
    (fun ij => v ij.1 ij.2) univ_nonempty
  have ne : S.Nonempty := by
    refine ⟨v u.1 u.2, bounded_of_potential (p := fun _ => 0) ?_⟩
    intro i j
    rw [zero_add, sub_nonpos]
    exact hu (i,j) (mem_univ _)
  let a := Classical.arbitrary ι
  have bl : BddBelow S := by
    refine ⟨v a a, fun t ht => sub_nonpos.mp ?_⟩
    exact ht (.edge a a)
  let ρ := sInf S
  have ok : Bounded (fun i j => v i j - ρ) := by
    intro i x hx
    obtain ⟨n, hn, he⟩ := shift_walk hx
    by_cases hz : n = 0
    · obtain ⟨t, ht⟩ := ne
      simpa only [hz, zero_mul, add_zero] using ht (he t)
    have pos := lt_of_le_of_ne hn (Ne.symm hz)
    have lb : ρ + x / n ≤ ρ := by
      apply le_csInf ne
      intro t ht
      rw [add_comm, ← le_sub_iff_add_le, div_le_iff₀ pos, mul_comm, ← neg_sub ρ t,
        mul_neg, le_neg_iff_add_nonpos_right]
      exact ht (he t)
    have hh : x / n ≤ 0 := (add_le_iff_nonpos_right _).mp lb
    rwa [div_le_iff₀ pos, zero_mul] at hh
  refine ⟨ρ, ok, critical_of_least ok ?_⟩
  intro n hn δ hd
  have pos : 0 < (n : ℝ) := by exact_mod_cast hn
  rw [nsmul_eq_mul, mul_comm, ← le_div_iff₀ pos]
  apply csInf_le bl
  intro i x hx
  have hh := scale_walk hx (n : ℝ)
  have he (i j : ι) : (n : ℝ) * (v i j - δ / n) = n • v i j - δ := by
    rw [mul_sub, nsmul_eq_mul, mul_div_cancel₀ _ pos.ne']
  simp only [he] at hh
  exact nonpos_of_mul_nonpos_right (hd hh) pos

end RealBound

end Sic4.PoleCycles

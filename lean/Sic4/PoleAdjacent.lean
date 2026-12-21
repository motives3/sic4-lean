import Sic4.TernaryMode
import Sic4.TernaryAdjacent

/-! A connected pair of good critical classes would give an adjacent
pair of supported triples after a single change of representatives. -/

noncomputable section
namespace Sic4.PoleClass
open IsLocalRing FourierTail FourierPair

variable {K I J : Type} [Field K] {V : ValuationSubring K}
    {R : Reciprocal K (1/5)} {δ : K} [Fintype I] [Fintype J]
    {A : Part R V δ I} {B : Part R V δ J}

/-- Combine the two disjoint label lists, with the outgoing triple first. -/
private def joined (dis : ∀ i j, A.label i ≠ B.label j) (q : Fin 3 ≃ I) (r : Fin 3 ≃ J) :
    Idx ↪ Label where
  toFun p := if p.1 then A.label (q p.2) else B.label (r p.2)
  inj' := by
    rintro ⟨s,i⟩ ⟨l,j⟩ h
    cases s <;> cases l
    · exact congrArg (fun z => (false,z)) (r.injective (B.label.injective h))
    · exact (dis (q j) (r i) h.symm).elim
    · exact (dis (q i) (r j) h).elim
    · exact congrArg (fun z => (true,z)) (q.injective (A.label.injective h))

/-- Extend the six prescribed factors by one on the remaining labels. -/
private theorem extend_weights (u : Idx ↪ Label) (z : Idx → K) (hn : ∀ i, z i ≠ 0) :
    ∃ w : Label → K, (∀ i, w i ≠ 0) ∧ ∀ i, w (u i) = z i := by
  classical
  let w (a : Label) := if h : ∃ i, u i = a then z h.choose else 1
  refine ⟨w, ?_, ?_⟩
  · intro a
    unfold w
    split
    · exact hn _
    · exact one_ne_zero
  · intro i
    have h : ∃ j, u j = u i := ⟨i,rfl⟩
    unfold w
    rw [dif_pos h, u.injective h.choose_spec]

open PoleReduction

/-- A forward unit residue fixes the reverse residue by reciprocity,
even when the two individual scale factors are not units. -/
private theorem reverse_unit [NeZero (5 : ResidueField V)] {a b : Label} (hne : a ≠ b)
    {x y : K} (hx : x ≠ 0) (hy : y ≠ 0)
    (h : Reduces V (x * R.gram a b / y) 1) :
    Reduces V (y * R.gram b a / x) (1/(5*1)) := by
  have hr : Reduces V (5 : K) 5 := ⟨5, map_ofNat V.toSubring.subtype 5,
    map_ofNat (residue V) 5⟩
  have hh := (hr.mul h).inv (mul_ne_zero (NeZero.ne _) one_ne_zero)
  have hp : (x * R.gram a b / y) * (y * R.gram b a / x) = 1/5 := by
    have ho : R.gram a b * R.gram b a = 1/5 := R.angle _ _ hne
    refine Eq.trans ?_ ho
    field_simp
  have hi : (5 * (x * R.gram a b / y))⁻¹ = y * R.gram b a / x :=
    inv_eq_of_mul_eq_one_right (by rw [mul_assoc, hp, R.forced_angle])
  rw [hi] at hh
  rw [one_div (5 * 1 : ResidueField V)]
  exact hh

/-- The two independent triple gauges are compatible. Multiplying
the whole outgoing triple by the cross scale leaves its internal entries unchanged
and normalizes the forward cross block to a matrix of ones. -/
private theorem aligned [NeZero (5 : ResidueField V)] (dis : ∀ i j, A.label i ≠ B.label j)
    (t : K) (nd : t ≠ 0)
    (red : ∀ i j, Reduces V (t * R.gram (A.label i) (B.label j)) (A.r i * B.v j))
    (q : Fin 3 ≃ I) (r : Fin 3 ≃ J) {x y : Fin 3 → K}
    (hx : ∀ i, x i ≠ 0) (hy : ∀ i, y i ≠ 0)
    (rx : ∀ i, Reduces V (x i) (A.r (q i))⁻¹) (ry : ∀ i, Reduces V (y i) (B.v (r i)))
    (P : Matrix Idx Idx (ResidueField V))
    (aa : ∀ i j, Reduces V (x i * R.gram (A.label (q i)) (A.label (q j)) / x j)
      (P (true,i) (true,j)))
    (bb : ∀ i j, Reduces V (y i * R.gram (B.label (r i)) (B.label (r j)) / y j)
      (P (false,i) (false,j)))
    (fwd : ∀ i j, P (true,i) (false,j) = 1)
    (rev : ∀ i j, P (false,i) (true,j) = 1/(5*1))
    (elim : ∀ (u : Idx ↪ Label) (w : Label → K), (∀ i, w i ≠ 0) →
      (∀ i j, Reduces V (w (u i) * R.gram (u i) (u j) / w (u j)) (P i j)) → False) :
    False := by
  let u := joined (A := A) (B := B) dis q r
  let z (p : Idx) := if p.1 then t * x p.2 else y p.2
  have hz : ∀ p, z p ≠ 0 := by
    rintro ⟨s,i⟩
    cases s
    · exact hy i
    · exact mul_ne_zero nd (hx i)
  obtain ⟨w,hw,ew⟩ := extend_weights u z hz
  have forward (i j : Fin 3) :
      Reduces V (t * x i * R.gram (A.label (q i)) (B.label (r j)) / y j) 1 := by
    have h := ((rx i).mul (red (q i) (r j))).div (ry j) (B.vn _)
    rw [← mul_assoc, mul_comm (x i) t, ← mul_assoc, inv_mul_cancel₀ (A.rn _),
      one_mul, div_self (B.vn _)] at h
    exact h
  apply elim u w hw
  rintro ⟨s,i⟩ ⟨l,j⟩
  rw [ew, ew]
  cases s <;> cases l
  · exact bb i j
  · rw [rev]
    exact reverse_unit (dis (q j) (r i)) (mul_ne_zero nd (hx j)) (hy i) (forward j i)
  · rw [fwd]
    exact forward i j
  · change Reduces V (t * x i * R.gram (A.label (q i)) (A.label (q j)) / (t * x j))
      (P (true,i) (true,j))
    rw [mul_assoc, mul_div_mul_left _ _ nd]
    exact aa i j

theorem no_scaled_edge (g : Ground V) (dis : ∀ i j, A.label i ≠ B.label j)
    (t : K) (nd : t ≠ 0)
    (red : ∀ i j, Reduces V (t * R.gram (A.label i) (B.label j)) (A.r i * B.v j))
    (ha : Good A) (hb : Good B) : False := by
  let q := (Fintype.equivFinOfCardEq ha.1).symm
  let r := (Fintype.equivFinOfCardEq hb.1).symm
  letI := g.five
  rcases g.cases with h|h
  · obtain ⟨ea,ka,x,hea,hka,hx,rx,aa⟩ := ha.outgoing q
    obtain ⟨eb,kb,y,heb,hkb,hy,ry,bb⟩ := hb.incoming r
    let e (s : Bool) := if s then ea else eb
    let k (s : Bool) := if s then ka else kb
    have he : ∀ s, e s ^ 2 + e s + 1 = 0 := by rintro (_|_) <;> assumption
    have hk : ∀ s, 15 * k s * (1 - k s) = 4 := by rintro (_|_) <;> assumption
    exact aligned dis t nd red q r hx hy rx ry (pair e k 1) aa bb
      (fun _ _ => rfl) (fun _ _ => rfl) (fun u => no_adjacent_gauge R u he hk one_ne_zero)
  · obtain ⟨ea,x,hea,hx,rx,aa⟩ := ha.ternaryOut q
    obtain ⟨eb,y,heb,hy,ry,bb⟩ := hb.ternaryIn r
    let e (s : Bool) := if s then ea else eb
    have he : ∀ s, e s ^ 2 = -1 := by rintro (_|_) <;> assumption
    exact aligned dis t nd red q r hx hy rx ry (Ternary.pair e 1) aa bb
      (fun _ _ => rfl) (fun _ _ => rfl) (fun u => Ternary.no_adjacent_gauge R u he one_ne_zero)

theorem Connect.not_both (ab : Connect A B) (g : Ground V) (nd : δ ≠ 0)
    (ha : Good A) (hb : Good B) : False :=
  no_scaled_edge g ab.dis δ nd ab.red ha hb

end Sic4.PoleClass

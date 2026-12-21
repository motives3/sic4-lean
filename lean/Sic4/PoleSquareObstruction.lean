import Sic4.PoleSquareScale

/-! No four consecutive critical rectangles with the local moment
conditions. The proof uses the same cut at two choices of scale. -/
noncomputable section
namespace Sic4.PoleClass
open IsLocalRing FourierTail PoleCut PoleSquare Matrix

variable {K I J L M : Type} [Field K] {V : ValuationSubring K}
    {R : Reciprocal K (1/5)} {δ : K} [Fintype I] [Fintype J] [Fintype L] [Fintype M]
    {A : Part R V δ I} {B : Part R V δ J} {C : Part R V δ L} {D : Part R V δ M}
    [NeZero (5 : ResidueField V)] [NeZero (2 : ResidueField V)]

/-- A class which fails the compatibility test has a nonzero bordered
minor after internal scaling, even when some internal entries have poles. -/
theorem bad_border (n : ¬ Good A) (T : Balanced A) :
    ∃ i i' j j', border T.D A.r A.v i i' j j' ≠ 0 := by
  by_contra! h
  exact n (T.good h)

omit [NeZero (2 : ResidueField V)] in
private theorem vanishing_reverse {i j : Label} (ij : i ≠ j) (h : R.gram i j ∉ V) :
    Reduces V (R.gram j i) 0 := by
  have t : Reduces V 5 5 := by simpa using reduces_nat V 5
  have f : Reduces V (1/5) (1/5) :=
    Reduces.div (show Reduces V 1 1 from ⟨1,rfl,map_one _⟩) t (NeZero.ne _)
  have e : R.gram j i = (R.gram i j)⁻¹ * (1/5) := by
    apply mul_left_cancel₀ (R.gram_ne i j)
    rw [← mul_assoc,mul_inv_cancel₀ (R.gram_ne i j),one_mul]
    exact R.angle i j ij
  rw [e]
  simpa only [zero_mul] using (inv_red_of_pole h).mul f

omit [NeZero (2 : ResidueField V)] in
/-- At scale one the opposite link factors uniformly through the two
chosen neighboring profiles. The factor at right is independent of b,d. -/
theorem Circuit.link_identity (w : Circuit A B C D) (T : Balanced A)
    (b : J) (c : L) (d : M) {P Q : I → ResidueField V} {z : ResidueField V}
    (p : ∀ i, Reduces V (δ * R.gram (A.label i) (C.label c)) (P i))
    (q : ∀ j, Reduces V (δ * R.gram (C.label c) (A.label j)) (Q j))
    (bd : Reduces V (T.t * R.gram (B.label b) (D.label d)) z)
    (i i' j j' : I) :
    (B.r b * D.v d) * ((C.v c * C.r c) * border T.D A.r A.v i i' j j') =
      z * link A.r A.v P Q i i' j j' :=
  w.test T b c d 1 one_ne_zero V.one_mem (by simpa only [div_one] using w.hd.mem)
    (by simpa only [div_one] using p) q (by simpa only [one_mul] using bd) i i' j j'

omit [NeZero (5 : ResidueField V)] [NeZero (2 : ResidueField V)] in
private theorem left_ne (T : Balanced A) (b : J) (c : L) (d : M) {i i' j j' : I}
    (hn : border T.D A.r A.v i i' j j' ≠ 0) :
    (B.r b * D.v d) * ((C.v c * C.r c) * border T.D A.r A.v i i' j j') ≠ 0 :=
  mul_ne_zero (mul_ne_zero (B.rn b) (D.vn d)) (mul_ne_zero (mul_ne_zero (C.vn c) (C.rn c)) hn)

/-- An incompatible A forces the entire reverse D-to-B chord to be integral. -/
theorem Circuit.back_bounded (w : Circuit A B C D) (n : ¬ Good A) (d : M) (b : J) :
    R.gram (D.label d) (B.label b) ∈ V := by
  by_contra h
  obtain ⟨c⟩ := C.nonempty
  obtain ⟨T⟩ := A.balance
  obtain ⟨i,i',j,j',hn⟩ := bad_border n T
  choose P hp using fun i => red_of_mem (w.bound (A.label i) (C.label c))
  choose Q hq using fun j => red_of_mem (w.bound (C.label c) (A.label j))
  have hz : Reduces V (T.t * R.gram (B.label b) (D.label d)) 0 := by
    rw [mul_comm]
    exact Reduces_zero_mul (vanishing_reverse (w.bd b d).symm h) T.integral
  have e := w.link_identity T b c d hp hq hz i i' j j'
  rw [zero_mul] at e
  exact left_ne (B := B) (C := C) (D := D) T b c d hn e

/-- If the C-to-A profiles are bounded, B-to-D must have a pole
at every pair whenever A is incompatible. -/
theorem Circuit.front_pole (w : Circuit A B C D) (n : ¬ Good A)
    (back : ∀ c i, R.gram (C.label c) (A.label i) ∈ V)
    (b : J) (d : M) : R.gram (B.label b) (D.label d) ∉ V := by
  intro hbd
  obtain ⟨c⟩ := C.nonempty
  obtain ⟨T⟩ := A.balance
  obtain ⟨i,i',j,j',hn⟩ := bad_border n T
  choose P hp using fun i => red_of_mem (w.bound (A.label i) (C.label c))
  obtain ⟨z,hz⟩ := red_of_mem (V.mul_mem _ _ T.integral hbd)
  have e := w.link_identity T b c d hp (Q := 0)
    (fun j => Reduces_zero_mul w.hd (back c j)) hz i i' j j'
  rw [link_zero_Q,mul_zero] at e
  exact left_ne (B := B) (C := C) (D := D) T b c d hn e

/-- Testing instead at scale δ rules out two consecutive failures. -/
theorem Circuit.one_good (w : Circuit A B C D) : Good A ∨ Good B := by
  by_contra! hab
  obtain ⟨b⟩ := B.nonempty
  obtain ⟨c⟩ := C.nonempty
  obtain ⟨d⟩ := D.nonempty
  obtain ⟨T⟩ := A.balance
  obtain ⟨i,i',j,j',hn⟩ := bad_border hab.1 T
  have pole := w.rotate.front_pole hab.2 (w.back_bounded hab.1)
  have hp (i : I) : Reduces V (δ/δ * R.gram (A.label i) (C.label c)) 0 := by
    rw [div_self w.nd,one_mul]
    exact vanishing_reverse (w.ac i c).symm (pole c i)
  choose Q hq using fun j => red_of_mem (w.bound (C.label c) (A.label j))
  obtain ⟨z,hz⟩ := red_of_mem (V.mul_mem _ _ T.integral (w.bound (B.label b) (D.label d)))
  have e := w.test T b c d δ w.nd w.hd.mem (by rw [div_self w.nd]; exact V.one_mem)
    (P := 0) hp hq hz i i' j j'
  rw [link_zero_P,mul_zero] at e
  exact left_ne (B := B) (C := C) (D := D) T b c d hn e

/-- Incompatible opposite classes would force a scaled connection
between the other two. One scale works for the entire chord. -/
theorem Circuit.opposite_edge (w : Circuit A B C D) (na : ¬ Good A) (nc : ¬ Good C) :
    ∃ t : K, t ≠ 0 ∧ ∀ b d, Reduces V (t * R.gram (B.label b) (D.label d))
      (B.r b * D.v d) := by
  obtain ⟨c⟩ := C.nonempty
  obtain ⟨T⟩ := A.balance
  obtain ⟨i,i',j,j',hn⟩ := bad_border na T
  choose P hp using fun i => red_of_mem (w.bound (A.label i) (C.label c))
  choose Q hq using fun j => red_of_mem (w.bound (C.label c) (A.label j))
  let L₀ := link A.r A.v P Q i i' j j'
  let H := C.v c * C.r c * border T.D A.r A.v i i' j j'
  have hnH : H ≠ 0 := mul_ne_zero (mul_ne_zero (C.vn c) (C.rn c)) hn
  have bounded := w.rotate.rotate.back_bounded nc
  choose z hz using fun b d => red_of_mem (V.mul_mem _ _ T.integral (bounded b d))
  have eq (b d) : (B.r b * D.v d) * H = z b d * L₀ :=
    w.link_identity T b c d hp hq (hz b d) i i' j j'
  have nl : L₀ ≠ 0 := by
    obtain ⟨b⟩ := B.nonempty
    obtain ⟨d⟩ := D.nonempty
    exact right_ne_zero_of_mul ((eq b d).symm.trans_ne
      (mul_ne_zero (mul_ne_zero (B.rn b) (D.vn d)) hnH))
  obtain ⟨s,hs⟩ := residue_surjective (L₀/H)
  have sn : (s : K) ≠ 0 := by
    intro he
    have e : s = 0 := Subtype.ext he
    exact div_ne_zero nl hnH (hs.symm.trans (by rw [e,map_zero]))
  have hred : Reduces V (s : K) (L₀/H) := ⟨s,rfl,hs⟩
  refine ⟨(s : K)*T.t,mul_ne_zero sn T.tn,fun b d => ?_⟩
  have he : z b d * (L₀/H) = B.r b * D.v d := by
    rw [← mul_div_assoc, ← eq, mul_div_cancel_right₀ _ hnH]
  have h := (hz b d).mul hred
  rw [he,mul_comm _ (s : K),← mul_assoc] at h
  exact h

theorem Circuit.opposite_good (w : Circuit A B C D) (g : PoleReduction.Ground V) : Good A ∨ Good C := by
  by_contra! h
  obtain ⟨t,nt,ht⟩ := w.opposite_edge h.1 h.2
  exact no_scaled_edge g w.bd t nt ht (w.one_good.resolve_left h.1)
    (w.rotate.rotate.one_good.resolve_left h.2)

/-- The four classes cannot occur, even if the two opposite rectangles
contain other critical edges or if some labels lie outside the classes. -/
theorem Circuit.impossible (w : Circuit A B C D) (g : PoleReduction.Ground V) : False := by
  rcases w.opposite_good g with ha|hc
  · rcases w.rotate.opposite_good g with hb|hd
    · exact w.ab.not_both g w.nd ha hb
    · exact w.da.not_both g w.nd hd ha
  · rcases w.rotate.opposite_good g with hb|hd
    · exact w.bc.not_both g w.nd hb hc
    · exact w.cd.not_both g w.nd hc hd

end Sic4.PoleClass

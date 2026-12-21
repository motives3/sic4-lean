import Sic4.PoleSquareCut
import Sic4.PoleRescaledCut
import Sic4.PoleAdjacent

/-! A five-row test allowing arbitrary chords of a cycle of four classes. -/
noncomputable section
namespace Sic4.PoleClass
open IsLocalRing FourierTail PoleCut PoleSquare Matrix

variable {K I J L M : Type} [Field K] {V : ValuationSubring K}
    {R : Reciprocal K (1/5)} {δ : K} [Fintype I] [Fintype J] [Fintype L] [Fintype M]
    {A : Part R V δ I} {B : Part R V δ J} {C : Part R V δ L} {D : Part R V δ M}

/-- Opposite classes are disjoint, but chords in either direction are allowed. -/
structure Circuit (A : Part R V δ I) (B : Part R V δ J)
    (C : Part R V δ L) (D : Part R V δ M) : Prop where
  nd : δ ≠ 0
  hd : Reduces V δ 0
  bound : ∀ i j, δ * R.gram i j ∈ V
  ab : Connect A B
  bc : Connect B C
  cd : Connect C D
  da : Connect D A
  ac : ∀ i j, A.label i ≠ C.label j
  bd : ∀ i j, B.label i ≠ D.label j

theorem Circuit.rotate (w : Circuit A B C D) : Circuit B C D A :=
  ⟨w.nd,w.hd,w.bound,w.bc,w.cd,w.da,w.ab,w.bd,fun i j => (w.ac j i).symm⟩

theorem Reduces_zero_mul {a b : K} (ha : Reduces V a 0) (hb : b ∈ V) :
    Reduces V (a*b) 0 := by
  obtain ⟨x,hx⟩ := red_of_mem hb
  simpa only [zero_mul] using ha.mul hx

variable [NeZero (5 : ResidueField V)]

/-- The extra free scale m transfers weight between the two opposite
rectangles. We use both m = 1 and m = δ. -/
theorem Circuit.test (w : Circuit A B C D) (T : Balanced A)
    (b : J) (c : L) (d : M) (m : K) (mn : m ≠ 0) (mv : m ∈ V) (qv : δ/m ∈ V)
    {P Q : I → ResidueField V} {z : ResidueField V}
    (p : ∀ i, Reduces V (δ/m * R.gram (A.label i) (C.label c)) (P i))
    (q : ∀ j, Reduces V (δ * R.gram (C.label c) (A.label j)) (Q j))
    (bd : Reduces V (T.t * (m * R.gram (B.label b) (D.label d))) z)
    (i i' j j' : I) :
    (B.r b * D.v d) * ((C.v c * C.r c) * border T.D A.r A.v i i' j j') =
      z * link A.r A.v P Q i i' j j' := by
  have tn := T.tn
  have dn := w.nd
  let s := T.t*m
  let t := δ/(T.t*m)
  have rev {U W : Type} [Fintype U] [Fintype W] {E : Part R V δ U} {F : Part R V δ W}
      (ef : Connect E F) (a : U) (l : W) :
      Reduces V (R.gram (F.label l) (E.label a)) 0 := by
    have H := w.hd.mul (ef.reverse w.nd a l)
    rw [zero_mul,mul_div_cancel₀ _ dn] at H
    exact H
  have AA (x y) : Reduces V (T.t * R.gram (A.label x) (A.label y) * 1) (T.D x y) := by
    rw [mul_one]
    exact T.red x y
  have AB (x) : Reduces V (T.t * R.gram (A.label x) (B.label b) * (δ/T.t))
      (A.r x * B.v b) := by
    convert w.ab.red x b using 1
    field_simp
  have AC (x) : Reduces V (T.t * R.gram (A.label x) (C.label c) * t) (P x) := by
    convert p x using 1
    dsimp only [t]
    field_simp
  have AD (x) : Reduces V (T.t * R.gram (A.label x) (D.label d) * 1) 0 := by
    rw [mul_one,mul_comm]
    exact Reduces_zero_mul (rev w.da d x) T.integral
  have BA (y) : Reduces V (s * R.gram (B.label b) (A.label y) * 1) 0 := by
    rw [mul_one,mul_comm]
    exact Reduces_zero_mul (rev w.ab y b) (V.mul_mem _ _ T.integral mv)
  have BB : Reduces V (s * R.gram (B.label b) (B.label b) * (δ/T.t)) 0 := by
    rw [Reciprocal.gram,R.unit,mul_one]
    convert Reduces_zero_mul w.hd mv using 1
    dsimp only [s]
    field_simp
  have BC : Reduces V (s * R.gram (B.label b) (C.label c) * t) (B.r b * C.v c) := by
    convert w.bc.red b c using 1
    dsimp only [s,t]
    field_simp
  have BD : Reduces V (s * R.gram (B.label b) (D.label d) * 1) z := by
    rw [mul_one]
    exact (by rw [show s = T.t*m from rfl, mul_assoc]; exact bd)
  have CA (y) : Reduces V (δ * R.gram (C.label c) (A.label y) * 1) (Q y) := by
    rw [mul_one]
    exact q y
  have CB : Reduces V (δ * R.gram (C.label c) (B.label b) * (δ/T.t)) 0 := by
    rw [mul_comm]
    exact Reduces_zero_mul T.small (w.bound _ _)
  have CC : Reduces V (δ * R.gram (C.label c) (C.label c) * t) 0 := by
    rw [Reciprocal.gram,R.unit,mul_one]
    convert Reduces_zero_mul T.small qv using 1
    dsimp only [t]
    field_simp
  have CD : Reduces V (δ * R.gram (C.label c) (D.label d) * 1) (C.r c * D.v d) := by
    rw [mul_one]
    exact w.cd.red c d
  have DA (y) : Reduces V (δ * R.gram (D.label d) (A.label y) * 1) (D.r d * A.v y) := by
    rw [mul_one]
    exact w.da.red d y
  have DB : Reduces V (δ * R.gram (D.label d) (B.label b) * (δ/T.t)) 0 := by
    rw [mul_comm]
    exact Reduces_zero_mul T.small (w.bound _ _)
  have DC : Reduces V (δ * R.gram (D.label d) (C.label c) * t) 0 := by
    convert Reduces_zero_mul (Reduces_zero_mul T.small qv) (rev w.cd c d).mem using 1
    dsimp only [t]
    field_simp
  have DD : Reduces V (δ * R.gram (D.label d) (D.label d) * 1) 0 := by
    rw [Reciprocal.gram,R.unit,mul_one,mul_one]
    exact w.hd
  apply square_cut T.D A.r A.v P Q i i' j j' (B.v b) (B.r b) (C.v c) (C.r c)
    (D.v d) (D.r d) z _ (B.vn b) (D.rn d)
  apply rect_rank (R := R)
    (U := ![A.label i,A.label i',B.label b,C.label c,D.label d])
    (W := ![A.label j,A.label j',B.label b,C.label c,D.label d])
    (s := ![T.t,T.t,s,δ,δ]) (t := ![1,1,δ/T.t,t,1])
  intro a l
  fin_cases a <;> fin_cases l
  · exact AA i j
  · exact AA i j'
  · exact AB i
  · exact AC i
  · exact AD i
  · exact AA i' j
  · exact AA i' j'
  · exact AB i'
  · exact AC i'
  · exact AD i'
  · exact BA j
  · exact BA j'
  · exact BB
  · exact BC
  · exact BD
  · exact CA j
  · exact CA j'
  · exact CB
  · exact CC
  · exact CD
  · exact DA j
  · exact DA j'
  · exact DB
  · exact DC
  · exact DD

end Sic4.PoleClass

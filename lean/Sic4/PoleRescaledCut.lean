import Sic4.PoleBalance
import Sic4.PoleCut

/-! A rectangular five-minor test for two consecutive classes.
Row and column scalings are independent, including at the third vertex. -/
noncomputable section
namespace Sic4.PoleClass
open IsLocalRing FourierTail PoleCut Matrix
variable {K I J L : Type} [Field K] {V : ValuationSubring K}
    {R : Reciprocal K (1/5)} {δ : K} [Fintype I] [Fintype J] [Fintype L]
    {A : Part R V δ I} {B : Part R V δ J} {C : Part R V δ L}

theorem rect_rank {U W : Fin 5 → Label} {s t : Fin 5 → K}
    {D : Matrix (Fin 5) (Fin 5) (ResidueField V)}
    (h : ∀ i j, Reduces V (s i * R.gram (U i) (W j) * t j) (D i j)) : D.rank ≤ 4 := by
  let hb := fun i j => (h i j).mem
  have eq : D = FourierPivot.scaledRect V R U W s t hb := by
    ext i j
    exact (h i j).unique ⟨⟨_,hb i j⟩,rfl,rfl⟩
  rw [eq]
  exact FourierPivot.scaledRectRank _ _ _ _ _ _ hb

variable [NeZero (5 : ResidueField V)]

theorem Connect.reverse_scaled (ab : Connect A B) (nd : δ ≠ 0) (hd : Reduces V δ 0)
    (i : I) (j : J) : Reduces V (δ * R.gram (B.label j) (A.label i)) 0 := by
  have e := hd.sq.mul (ab.reverse nd i j)
  rw [zero_pow (by decide : 2 ≠ 0),zero_mul] at e
  convert e using 1
  field_simp

private theorem scale_block (ab : Connect A B) (bc : Connect B C) (ca : Connect C A)
    (nd : δ ≠ 0) (hd : Reduces V δ 0) (M : Balanced A) (N : Balanced B) (c : L)
    (i i' j j' : I) (k k' l l' : J) :
    ∃ w x y z, (block M.D A.r (fun j => C.r c * A.v j) i i' j j'
      N.D (fun k => B.r k * C.v c) B.v k k' l l' w x y z).rank ≤ 4 := by
  have nm := M.tn
  have nn := N.tn
  let s := M.t*N.t/δ
  let t := δ^2/(M.t*N.t)
  have AA (i j) : Reduces V (M.t * R.gram (A.label i) (A.label j) * 1) (M.D i j) := by
    rw [mul_one]
    exact M.red i j
  have AB (i l) : Reduces V (M.t * R.gram (A.label i) (B.label l) * (δ/M.t))
      (A.r i * B.v l) := by
    convert ab.red i l using 1
    field_simp
  have AC (i) : Reduces V (M.t * R.gram (A.label i) (C.label c) * t) 0 := by
    have H := N.small.mul (ca.reverse_scaled nd hd c i)
    rw [mul_zero] at H
    convert H using 1
    dsimp only [t]
    field_simp
  have BB (k l) : Reduces V (s * R.gram (B.label k) (B.label l) * (δ/M.t))
      (N.D k l) := by
    convert N.red k l using 1
    dsimp only [s]
    field_simp
  have BC (k) : Reduces V (s * R.gram (B.label k) (C.label c) * t) (B.r k * C.v c) := by
    convert bc.red k c using 1
    dsimp only [s,t]
    field_simp
  have CA (j) : Reduces V (δ * R.gram (C.label c) (A.label j) * 1) (C.r c * A.v j) := by
    rw [mul_one]
    exact ca.red c j
  have CB (l) : Reduces V (δ * R.gram (C.label c) (B.label l) * (δ/M.t)) 0 := by
    simpa only [zero_mul] using (bc.reverse_scaled nd hd l c).mul M.small
  have CC : Reduces V (δ * R.gram (C.label c) (C.label c) * t) 0 := by
    have H := hd.mul (M.small.mul N.small)
    rw [mul_zero,mul_zero] at H
    rw [Reciprocal.gram,R.unit,mul_one]
    convert H using 1
    dsimp only [t]
    field_simp
  obtain ⟨w,hw⟩ := ab.lower nd M N k j
  obtain ⟨x,hx⟩ := ab.lower nd M N k j'
  obtain ⟨y,hy⟩ := ab.lower nd M N k' j
  obtain ⟨z,hz⟩ := ab.lower nd M N k' j'
  refine ⟨w,x,y,z,rect_rank (R := R)
    (U := ![A.label i,A.label i',B.label k,B.label k',C.label c])
    (W := ![A.label j,A.label j',B.label l,B.label l',C.label c])
    (s := ![M.t,M.t,s,s,δ]) (t := ![1,1,δ/M.t,δ/M.t,t]) ?_⟩
  intro a b
  fin_cases a <;> fin_cases b
  · exact AA i j
  · exact AA i j'
  · exact AB i l
  · exact AB i l'
  · exact AC i
  · exact AA i' j
  · exact AA i' j'
  · exact AB i' l
  · exact AB i' l'
  · exact AC i'
  · exact hw
  · exact hx
  · exact BB k l
  · exact BB k l'
  · exact BC k
  · exact hy
  · exact hz
  · exact BB k' l
  · exact BB k' l'
  · exact BC k'
  · exact CA j
  · exact CA j'
  · exact CB l
  · exact CB l'
  · exact CC

/-- Two consecutive classes cannot both violate the internal Fourier
compatibility test. The internal pole orders may be different. -/
theorem Connect.one_good [NeZero (2 : ResidueField V)] (ab : Connect A B) (bc : Connect B C) (ca : Connect C A)
    (nd : δ ≠ 0) (hd : Reduces V δ 0) : Good A ∨ Good B := by
  obtain ⟨M⟩ := A.balance
  obtain ⟨N⟩ := B.balance
  obtain ⟨c⟩ := C.nonempty
  have p (i i' j j' : I) (k k' l l' : J) :
      border M.D A.r A.v i i' j j' * border N.D B.r B.v k k' l l' = 0 := by
    obtain ⟨w,x,y,z,hr⟩ := scale_block ab bc ca nd hd M N c i i' j j' k k' l l'
    have hc := cut M.D A.r (fun j => C.r c * A.v j) i i' j j'
      N.D (fun k => B.r k * C.v c) B.v k k' l l' w x y z hr
    apply (mul_eq_zero.mp (show (C.r c * C.v c) * (border M.D A.r A.v i i' j j' *
      border N.D B.r B.v k k' l l') = 0 from ?_)).resolve_left (mul_ne_zero (C.rn c) (C.vn c))
    rw [← hc]
    unfold border
    ring
  exact (all_or_all M.D A.r A.v N.D B.r B.v p).imp M.good N.good

end Sic4.PoleClass

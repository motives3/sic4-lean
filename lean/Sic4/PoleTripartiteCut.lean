import Sic4.PoleSquareScale

/-! A rank-two minor opposite a complete class forces compatibility.
The same rectangular test works for sparse and full forward blocks. -/

noncomputable section
namespace Sic4.PoleClass
open Matrix IsLocalRing FourierTail PoleCut
open scoped Classical

variable {K I J L : Type} [Field K] {V : ValuationSubring K}
    {R : Reciprocal K (1/5)} {δ : K} [Fintype L] {C : Part R V δ L}

private theorem rect_det {α : Type} [Fintype α] [DecidableEq α] (size : 4 < Fintype.card α)
    {U W : α → Label} {s t : α → K} {D : Matrix α α (ResidueField V)}
    (h : ∀ i j, Reduces V (s i * R.gram (U i) (W j) * t j) (D i j)) : D.det = 0 := by
  let hb := fun i j => (h i j).mem
  have eq : D = FourierPivot.scaledRect V R U W s t hb := by
    ext i j
    exact (h i j).unique ⟨⟨_,hb i j⟩,rfl,rfl⟩
  have hr : D.rank ≤ 4 := by
    rw [eq]
    exact FourierPivot.scaledRectRank _ _ _ _ _ _ hb
  by_contra hn
  have hu := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hn)
  rw [Matrix.rank_of_isUnit _ hu] at hr
  exact size.not_ge hr

variable [NeZero (5 : ResidueField V)]

/-- A critical edge gives zero in the reverse direction even before scaling. -/
private theorem small_reverse (nd : δ ≠ 0) (hd : Reduces V δ 0)
    {x y : Label} (dis : x ≠ y) {v : ResidueField V} (nz : v ≠ 0)
    (h : Reduces V (δ * R.gram x y) v) : Reduces V (R.gram y x) 0 := by
  have f : Reduces V 5 5 := by simpa using reduces_nat V 5
  have e : R.gram y x = δ * (5 * (δ * R.gram x y))⁻¹ := by
    rw [← div_eq_mul_inv]
    apply (eq_div_iff (mul_ne_zero (show (5:K) ≠ 0 from
      left_ne_zero_of_mul (R.forced_angle.trans_ne one_ne_zero))
      (mul_ne_zero nd (R.gram_ne _ _)))).mpr
    calc
      _ = δ * (5 * (R.gram x y * R.gram y x)) := by ring
      _ = δ := by rw [show R.gram x y * R.gram y x = 1/5 from R.angle _ _ dis,R.forced_angle,mul_one]
  rw [e]
  exact Reduces_zero_mul hd ((f.mul h).inv (mul_ne_zero (NeZero.ne _) nz)).mem

/-- The nonzero minor of the opposite rectangle is selected by two
independent row and column pairs. All four entries need not be nonzero. -/
theorem Part.good_of_minor [NeZero (2 : ResidueField V)] (C : Part R V δ L) (nd : δ ≠ 0) (hd : Reduces V δ 0)
    (a : I → Label) (b : J → Label)
    (bc : ∀ j k, b j ≠ C.label k) (ca : ∀ k i, C.label k ≠ a i)
    (bound : ∀ x y, δ * R.gram x y ∈ V)
    (selfB : ∀ j k, Reduces V (δ * R.gram (b j) (b k)) 0)
    (outgoing : ∀ i, ∃ v : ResidueField V, v ≠ 0 ∧
      ∀ k, Reduces V (δ * R.gram (C.label k) (a i)) (C.r k * v))
    (incoming : ∀ j, ∃ r : ResidueField V, r ≠ 0 ∧
      ∀ k, Reduces V (δ * R.gram (b j) (C.label k)) (r * C.v k))
    (u : Fin 2 → I) (w : Fin 2 → J) (M : Matrix (Fin 2) (Fin 2) (ResidueField V))
    (red : ∀ i j, Reduces V (δ * R.gram (a (u i)) (b (w j))) (M i j))
    (mn : M.det ≠ 0) : Good C := by
  obtain ⟨T⟩ := C.balance
  choose v vn hca using outgoing
  choose r rn hbc using incoming
  have ac (i k) : Reduces V (δ * R.gram (a i) (C.label k)) 0 :=
    Reduces_zero_mul hd (small_reverse nd hd (ca k i) (mul_ne_zero (C.rn _) (vn _)) (hca i k)).mem
  have cb (k j) : Reduces V (T.t * R.gram (C.label k) (b j)) 0 := by
    rw [mul_comm]
    exact Reduces_zero_mul (small_reverse nd hd (bc j k) (mul_ne_zero (rn _) (C.vn _))
      (hbc j k)) T.integral
  have xa (x) : Reduces V (δ * R.gram x (a (u 0)) * (δ/T.t)) 0 := by
    rw [mul_comm]
    exact Reduces_zero_mul T.small (bound _ _)
  have ca' (k) : Reduces V (T.t * R.gram (C.label k) (a (u 0)) * (δ/T.t)) (C.r k * v (u 0)) := by
    have ht := T.tn
    convert hca (u 0) k using 1
    field_simp
  apply T.good
  intro i i' j j'
  let H : Matrix (Fin 3) (Fin 3) (ResidueField V) :=
    !![0, r (w 0)*C.v j, r (w 0)*C.v j';
       C.r i*v (u 0), T.D i j, T.D i j';
       C.r i'*v (u 0), T.D i' j, T.D i' j']
  have zero : (Matrix.fromBlocks M 0 0 H).det = 0 := by
    apply rect_det (R:=R) (by simp)
      (U:=Sum.elim (fun l => a (u l)) ![b (w 0),C.label i,C.label i'])
      (W:=Sum.elim (fun l => b (w l)) ![a (u 0),C.label j,C.label j'])
      (s:=Sum.elim (fun _ => δ) ![δ,T.t,T.t])
      (t:=Sum.elim (fun _ => 1) ![δ/T.t,1,1])
    intro x y
    cases x with
    | inl x =>
      cases y with
      | inl y => change Reduces V (δ * R.gram (a (u x)) (b (w y)) * 1) (M x y)
                 rw [mul_one]
                 exact red _ _
      | inr y =>
        fin_cases y
        · exact xa _
        · change Reduces V (δ * R.gram (a (u x)) (C.label j) * 1) 0
          rw [mul_one]
          exact ac _ _
        · change Reduces V (δ * R.gram (a (u x)) (C.label j') * 1) 0
          rw [mul_one]
          exact ac _ _
    | inr x =>
      cases y with
      | inl y =>
        fin_cases x
        · change Reduces V (δ * R.gram (b (w 0)) (b (w y)) * 1) 0
          rw [mul_one]
          exact selfB _ _
        · change Reduces V (T.t * R.gram (C.label i) (b (w y)) * 1) 0
          rw [mul_one]
          exact cb _ _
        · change Reduces V (T.t * R.gram (C.label i') (b (w y)) * 1) 0
          rw [mul_one]
          exact cb _ _
      | inr y =>
        have unit {x : K} {v : ResidueField V} (h : Reduces V x v) : Reduces V (x * 1) v := by
          rwa [mul_one]
        fin_cases x <;> fin_cases y
        · exact xa _
        · exact unit (hbc (w 0) j)
        · exact unit (hbc (w 0) j')
        · exact ca' i
        · exact unit (T.red i j)
        · exact unit (T.red i j')
        · exact ca' i'
        · exact unit (T.red i' j)
        · exact unit (T.red i' j')
  rw [Matrix.det_fromBlocks_zero₂₁] at zero
  have hz := (mul_eq_zero.mp zero).resolve_left mn
  apply mul_left_cancel₀ (mul_ne_zero (rn (w 0)) (vn (u 0)))
  rw [mul_zero]
  rw [Matrix.det_fin_three] at hz
  simp [H] at hz
  linear_combination -hz

end Sic4.PoleClass

import Sic4.TernaryPole
import Sic4.TernaryFinite

/-! Five cyclic tails cannot realize the additive degree moments in
residue characteristic three, including when some ratios have poles. -/

namespace Sic4.Ternary
open IsLocalRing FourierTail

/-- The constant probe, three cyclic ratios and their reciprocals.
The functions take values in the valued field and degrees in the residue field. -/
inductive Probe {K F ι : Type} [Field K] [Field F] (x y z : ι → K) : (ι → K) → F → Prop where
  | one : Probe x y z 1 0
  | x : Probe x y z x 1
  | y : Probe x y z y 1
  | z : Probe x y z z 1
  | ix : Probe x y z x⁻¹ (-1)
  | iy : Probe x y z y⁻¹ (-1)
  | iz : Probe x y z z⁻¹ (-1)

section
variable {K ι : Type} [Field K] {V : ValuationSubring K}
    {x y z u v w : ι → K} {q : ResidueField V}

private def Edge (x y z : ι → K) (F : Type) [Field F] (u : ι → K) : Prop :=
  Probe x y z u (1 : F) ∧ Probe x y z u⁻¹ (-1 : F)

private theorem lift_probe {X Y Z : ι → ResidueField V}
    (hx : ∀ i, Reduces V (x i) (X i)) (hy : ∀ i, Reduces V (y i) (Y i))
    (hz : ∀ i, Reduces V (z i) (Z i)) (prod : ∀ i, X i * Y i * Z i = 1)
    {A : ι → ResidueField V} {s : ResidueField V} (t : Tag X Y Z A s) :
    ∃ f : ι → K, Probe x y z f s ∧ ∀ i, Reduces V (f i) (A i) := by
  have nz (i) : X i * Y i * Z i ≠ 0 := (prod i).trans_ne one_ne_zero
  cases t with
  | one => exact ⟨1,.one,fun _ => ⟨1,rfl,map_one _⟩⟩
  | x => exact ⟨x,.x,hx⟩
  | y => exact ⟨y,.y,hy⟩
  | z => exact ⟨z,.z,hz⟩
  | ix => exact ⟨x⁻¹,.ix,fun i => (hx i).inv
      (left_ne_zero_of_mul (left_ne_zero_of_mul (nz i)))⟩
  | iy => exact ⟨y⁻¹,.iy,fun i => (hy i).inv
      (right_ne_zero_of_mul (left_ne_zero_of_mul (nz i)))⟩
  | iz => exact ⟨z⁻¹,.iz,fun i => (hz i).inv (right_ne_zero_of_mul (nz i))⟩

variable [Fintype ι] [CharP (ResidueField V) 3]

private def TailData (x y z : ι → K) (q : ResidueField V) : Prop :=
  ∀ {f g : ι → K} {s t : ResidueField V}, Probe x y z f s → Probe x y z g t →
    Reduces V (∑ i, f i * g i) (-1 + q*(s+t))

private theorem TailData.pair (m : TailData x y z q) (a : Edge x y z (ResidueField V) u) :
    PairData V u (-1+q) (-1-q) := by
  have h3 : (3 : ResidueField V) = 0 := by simpa using CharP.cast_eq_zero (ResidueField V) 3
  have e : -1 + q*(1+1) = -1-q := by linear_combination q*h3
  have d : -1 + q*(-1 + -1) = -1+q := by linear_combination -q*h3
  constructor
  · simpa only [Pi.one_apply,mul_one,add_zero] using m a.1 .one
  · simpa only [pow_two,e] using m a.1 a.1
  · simpa only [Pi.one_apply,Pi.inv_apply,mul_one,add_zero,mul_neg_one,sub_eq_add_neg]
      using m a.2 .one
  · simpa only [Pi.inv_apply,pow_two,d] using m a.2 a.2

omit [CharP (ResidueField V) 3] in
private theorem TailData.mixed (m : TailData x y z q)
    (a : Edge x y z (ResidueField V) u) (b : Edge x y z (ResidueField V) v) :
    Reduces V (∑ i, u i * (v i)⁻¹) (-1) := by
  simpa only [Pi.inv_apply,add_neg_cancel,mul_zero,add_zero] using m a.1 b.2

/-- If w has integral reciprocal, invert all ratios and exchange the
first two. This reverses the degrees, hence changes q to -q. -/
private theorem TailData.no_opposite (m : TailData x y z q)
    (n : Fintype.card ι = 5) (hq : q^2 = -1) (prod : ∀ i, u i * v i * w i = 1)
    (a : Edge x y z (ResidueField V) u) (b : Edge x y z (ResidueField V) v)
    (c : Edge x y z (ResidueField V) w) (eu : ∃ i, u i ∉ V) (ev : ∃ i, (v i)⁻¹ ∉ V) :
    False := by
  have h3 : (3 : ResidueField V) = 0 := by simpa using CharP.cast_eq_zero (ResidueField V) 3
  letI : NeZero (2 : ResidueField V) := ⟨by
    intro e
    apply (one_ne_zero : (1 : ResidueField V) ≠ 0)
    linear_combination h3 - e⟩
  rcases one_side n (m.pair c) with iw|iw
  · exact no_pole_pair n hq (m.pair a) (m.pair b) prod (m.mixed b a) (m.mixed c a) eu ev iw
  have flip {f : ι → K} (e : Edge x y z (ResidueField V) f) :
      PairData V f⁻¹ (-1 + -q) (-1 - -q) := by
    simpa only [sub_neg_eq_add,sub_eq_add_neg,neg_neg] using (m.pair e).flip
  apply no_pole_pair (z := w⁻¹) n ((neg_sq q).trans hq) (flip b) (flip a) _ _ _ ev _ iw
  · intro i
    rw [Pi.inv_apply,Pi.inv_apply,Pi.inv_apply,← mul_inv,← mul_inv,mul_comm (v i),prod,inv_one]
  · simpa only [Pi.inv_apply,inv_inv,mul_comm] using m.mixed b a
  · simpa only [Pi.inv_apply,inv_inv,mul_comm] using m.mixed b c
  · simpa only [Pi.inv_apply,inv_inv] using eu

private theorem TailData.bounded (m : TailData x y z q)
    (n : Fintype.card ι = 5) (hq : q^2 = -1) (prod : ∀ i, u i * v i * w i = 1)
    (a : Edge x y z (ResidueField V) u) (b : Edge x y z (ResidueField V) v)
    (c : Edge x y z (ResidueField V) w) : ∀ i, u i ∈ V := by
  intro i
  by_contra e
  have iv : (v i)⁻¹ ∈ V := by
    by_contra f
    exact m.no_opposite n hq prod a b c ⟨i,e⟩ ⟨i,f⟩
  have iw : (w i)⁻¹ ∈ V := by
    by_contra f
    exact m.no_opposite n hq (fun j => by rw [mul_right_comm,prod]) a c b ⟨i,e⟩ ⟨i,f⟩
  have eq : u i = (v i)⁻¹ * (w i)⁻¹ := by
    rw [← mul_inv]
    exact (inv_eq_of_mul_eq_one_right (by rw [mul_comm _ (u i),← mul_assoc,prod])).symm
  exact e (eq.symm ▸ V.mul_mem _ _ iv iw)

end

/-- The pole obstruction forces all three ratios to be units. Their
residues would then give the forbidden finite configuration. -/
theorem no_five_tails {K ι : Type} [Field K] [Fintype ι] {V : ValuationSubring K}
    [CharP (ResidueField V) 3] {q : ResidueField V} {x y z : ι → K}
    (n : Fintype.card ι = 5) (hq : q^2 = -1)
    (prod : ∀ i, x i * y i * z i = 1)
    (m : ∀ {f g : ι → K} {s t : ResidueField V}, Probe x y z f s → Probe x y z g t →
      Reduces V (∑ i, f i * g i) (-1 + q*(s+t))) : False := by
  have data : TailData x y z q := m
  have a : Edge x y z (ResidueField V) x := ⟨.x,.ix⟩
  have b : Edge x y z (ResidueField V) y := ⟨.y,.iy⟩
  have c : Edge x y z (ResidueField V) z := ⟨.z,.iz⟩
  have ix := data.bounded n hq prod a b c
  have iy := data.bounded n hq (fun i => by rw [mul_comm (y i),prod]) b a c
  have iz := data.bounded n hq
    (fun i => by rw [mul_comm _ (x i),mul_comm (z i),← mul_assoc,prod]) c b a
  choose X hx using fun i => red_of_mem (ix i)
  choose Y hy using fun i => red_of_mem (iy i)
  choose Z hz using fun i => red_of_mem (iz i)
  have p (i) : X i * Y i * Z i = 1 := by
    have h := ((hx i).mul (hy i)).mul (hz i)
    rw [prod] at h
    exact h.unique ⟨1,rfl,map_one _⟩
  apply no_finite n hq p
  intro A B s t hA hB
  obtain ⟨f,hf,rf⟩ := lift_probe hx hy hz p hA
  obtain ⟨g,hg,rg⟩ := lift_probe hx hy hz p hB
  exact (reduces_sum (fun i => (rf i).mul (rg i))).unique (m hf hg)

end Sic4.Ternary

import Sic4.FourierTail
import Sic4.FourierScalars

/-! Passing from the neutral moments to integral cyclic ratios.
The initial identities concern sums, with no bound on individual terms. -/
noncomputable section
namespace Sic4.FourierTail
open IsLocalRing
variable {K ι : Type} [Field K] {V : ValuationSubring K}

inductive Test (x y z : ι → K) (e : ResidueField V) :
    (ι → K) → ResidueField V → Prop where
  | one : Test x y z e 1 1
  | xval : Test x y z e x e
  | yval : Test x y z e y e
  | zval : Test x y z e z e
  | ix : Test x y z e x⁻¹ e⁻¹
  | iy : Test x y z e y⁻¹ e⁻¹
  | iz : Test x y z e z⁻¹ e⁻¹

variable [Fintype ι]
def Neutral (x y z : ι → K) (e c d : ResidueField V) : Prop :=
  ∀ {f g : ι → K} {s t : ResidueField V},
    Test x y z e f s → Test x y z e g t →
    Reduces V (∑ i, f i * g i) (c+d*s*t)

variable {x y z : ι → K} {e c d : ResidueField V}

theorem Neutral.edge (m : Neutral x y z e c d) (he : e^2+e+1=0)
    {f : ι → K} (a : Test x y z e f e) (b : Test x y z e f⁻¹ e⁻¹) :
    PairData V f (c+d*e) (c+d*e^2) := by
  have inv : e⁻¹ = e^2 := inv_eq_of_mul_eq_one_right (by
    rw [← pow_succ',FourierScalars.cube_eq_one he])
  have sq : e⁻¹ * e⁻¹ = e := by
    rw [← mul_inv,← pow_two,← inv,inv_inv]
  refine ⟨?_,?_,?_,?_⟩
  · simpa only [Pi.one_apply,mul_one] using m a .one
  · simpa only [pow_two,mul_assoc] using m a a
  · simpa only [Pi.one_apply,Pi.inv_apply,mul_one,inv] using m b .one
  · simpa only [Pi.inv_apply,pow_two,mul_assoc,sq] using m b b

theorem Neutral.mixed (m : Neutral x y z e c d) (he : e^2+e+1=0)
    (h : c+d=5) {f g : ι → K} (a : Test x y z e f e) (b : Test x y z e g⁻¹ e⁻¹) :
    Reduces V (∑ i, f i * (g i)⁻¹) 5 := by
  have hn : e ≠ 0 := by intro h0; simp [h0] at he
  simpa only [Pi.inv_apply,mul_assoc,mul_inv_cancel₀ hn,mul_one,h] using m a b

theorem Reduces.inv {u : K} {w : ResidueField V} (h : Reduces V u w) (hw : w ≠ 0) :
    Reduces V u⁻¹ w⁻¹ := by
  obtain ⟨r,rfl,rfl⟩ := h
  have hunit := (IsLocalRing.residue_ne_zero_iff_isUnit r).mp hw
  obtain ⟨a,rfl⟩ := hunit
  have h₁ : ((a.val : V) : K) * (((a⁻¹).val : V) : K) = 1 :=
    congrArg (fun z : V => (z : K)) a.val_inv
  refine ⟨(a⁻¹).val,(inv_eq_of_mul_eq_one_right h₁).symm,?_⟩
  symm
  apply inv_eq_of_mul_eq_one_right
  have eq : a.val * (a⁻¹).val = (1 : V) := a.val_inv
  rw [← map_mul,eq,map_one]

/-- At five tails, matching all the moment sums precludes escape to
a pole in any of the three cyclic ratios. -/
theorem Neutral.integral [CharZero (ResidueField V)] (m : Neutral x y z e c d)
    (n : Fintype.card ι = 5) (he : e^2+e+1=0) (h : c+d=5)
    (hc : c ≠ 0) (hd : d ≠ 0) (p : ∀ i, x i * y i * z i = 1) :
    (∀ i, x i ∈ V) ∧ (∀ i, y i ∈ V) ∧ ∀ i, z i ∈ V := by
  have obs := FourierScalars.mixed_obstruction he h hc hd
  have ax := m.edge he .xval .ix
  have ay := m.edge he .yval .iy
  have az := m.edge he .zval .iz
  refine ⟨integral_of_mixed n ax ay az p (m.mixed he h .yval .ix) (m.mixed he h .zval .ix) obs,
    integral_of_mixed n ay ax az ?_ (m.mixed he h .xval .iy) (m.mixed he h .zval .iy) obs,
    integral_of_mixed n az ay ax ?_ (m.mixed he h .yval .iz) (m.mixed he h .xval .iz) obs⟩
  · intro i
    rw [mul_comm (y i),p]
  · intro i
    rw [mul_comm _ (x i),mul_comm (z i),← mul_assoc,p]

theorem Neutral.reduce [CharZero (ResidueField V)] (m : Neutral x y z e c d)
    (n : Fintype.card ι = 5) (he : e^2+e+1=0) (h : c+d=5)
    (hc : c ≠ 0) (hd : d ≠ 0) (p : ∀ i, x i * y i * z i = 1) :
    ∃ X Y Z : ι → ResidueField V,
      (∀ i, X i * Y i * Z i = 1) ∧ (∀ i, Reduces V (x i) (X i)) ∧
        (∀ i, Reduces V (y i) (Y i)) ∧ ∀ i, Reduces V (z i) (Z i) := by
  obtain ⟨hx,hy,hz⟩ := m.integral n he h hc hd p
  choose X hX using fun i => red_of_mem (hx i)
  choose Y hY using fun i => red_of_mem (hy i)
  choose Z hZ using fun i => red_of_mem (hz i)
  refine ⟨X,Y,Z,fun i => ?_,hX,hY,hZ⟩
  have hl := ((hX i).mul (hY i)).mul (hZ i)
  rw [p] at hl
  exact hl.unique ⟨1,rfl,map_one _⟩

end Sic4.FourierTail

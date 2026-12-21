import Sic4.FourierTransfer
import Sic4.FourierFinite

/-! No five tails at a Fourier triple, including escape to a pole. -/
noncomputable section
namespace Sic4.FourierTail
open IsLocalRing FourierFinite
variable {K ι : Type} [Field K] {V : ValuationSubring K}
    {x y z : ι → K} {X Y Z : ι → ResidueField V}
    {e c d : ResidueField V}

theorem lift_test (hX : ∀ i, Reduces V (x i) (X i))
    (hY : ∀ i, Reduces V (y i) (Y i)) (hZ : ∀ i, Reduces V (z i) (Z i))
    (p : ∀ i, X i * Y i * Z i = 1)
    {f : ι → ResidueField V} {s : ResidueField V} (t : Character X Y Z e f s) :
    ∃ g : ι → K, Test x y z e g s ∧ ∀ i, Reduces V (g i) (f i) := by
  have hn (i) : X i * Y i * Z i ≠ 0 := (p i).trans_ne one_ne_zero
  cases t with
  | one => exact ⟨1,.one, fun _ => ⟨1,rfl,map_one _⟩⟩
  | x => exact ⟨x,.xval,hX⟩
  | y => exact ⟨y,.yval,hY⟩
  | z => exact ⟨z,.zval,hZ⟩
  | ix => exact ⟨x⁻¹,.ix,fun i => (hX i).inv
      (left_ne_zero_of_mul (left_ne_zero_of_mul (hn i)))⟩
  | iy => exact ⟨y⁻¹,.iy,fun i => (hY i).inv
      (right_ne_zero_of_mul (left_ne_zero_of_mul (hn i)))⟩
  | iz => exact ⟨z⁻¹,.iz,fun i => (hZ i).inv (right_ne_zero_of_mul (hn i))⟩

variable [Fintype ι] [CharZero (ResidueField V)]

/-- Nonzero weights of a two-point neutral moment formula on five
valued tails must be actual multiplicities. Only the sums are assumed
integral. Their summands can have arbitrary valuations. -/
theorem Neutral.count (m : Neutral x y z e c d)
    (n : Fintype.card ι = 5) (he : e^2+e+1=0) (h : c+d=5)
    (hc : c ≠ 0) (hd : d ≠ 0) (p : ∀ i, x i * y i * z i = 1) :
    ∃ r : ℕ, r ≤ 5 ∧ c = (r : ResidueField V) := by
  obtain ⟨X,Y,Z,hp,hX,hY,hZ⟩ := m.reduce n he h hc hd p
  have hm : Moments X Y Z e c d := by
    intro f g s t hf hg
    obtain ⟨u,tu,hu⟩ := lift_test hX hY hZ hp hf
    obtain ⟨v,tv,hv⟩ := lift_test hX hY hZ hp hg
    exact (reduces_sum (fun i => (hu i).mul (hv i))).unique (m tu tv)
  simpa only [n] using weight_count n.le he hc hd hp hm

/-- After subtracting eight known Fourier profiles no five remaining
labels can satisfy all the neutral moments. -/
theorem no_five {k : ResidueField V} {a b : ℕ} (n : Fintype.card ι = 5)
    (he : e^2+e+1=0) (hk : 15*k*(1-k)=4) (ha : a+b=8)
    (p : ∀ i, x i * y i * z i = 1)
    (m : Neutral x y z e (FourierScalars.c k a) (FourierScalars.d k b)) : False := by
  have hc : FourierScalars.c k a ≠ 0 := by simpa using FourierScalars.c_ne_nat hk a 0
  have hd : FourierScalars.d k b ≠ 0 := by simpa using FourierScalars.d_ne_nat hk b 0
  obtain ⟨r,_,er⟩ := m.count n he (FourierScalars.c_add_d k ha) hc hd p
  exact FourierScalars.c_ne_nat hk a r er

end Sic4.FourierTail

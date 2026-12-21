import Sic4.TernaryCount
import Sic4.TernaryExactPeriod

/-! Two disjoint sets of labelled reference charts. Cubing exchanges them. -/
noncomputable section
namespace Sic4.SIC
open IsLocalRing Walsh FourierTail

variable {V : ValuationSubring ℂ} [CharP (ResidueField V) 3] {a : Label}
    {B : Matrix Label Label (ResidueField V)}

def cubeChart {F : Type} [Field F] [CharP F 3] (B : Matrix Label Label F) :=
  B.map (frobenius F 3)

theorem cubeChart_injective {F : Type} [Field F] [CharP F 3] :
    Function.Injective (cubeChart (F := F)) := by
  intro X Y e
  exact Matrix.ext fun i j => (frobenius F 3).injective (congrArg (fun M => M i j) e)

private theorem image_iff_sign {t j : ResidueField V} {e : Equiv.Perm Label}
    (hj : j^2 = -1) (ht : (t^2 - 2)^2 = -1)
    (eq : ∀ x y, B x y = modelChart t j (e a) (e x) (e y)) :
    B ∈ StandardImage V a ↔ Reduces V (Real.sqrt 5 : ℂ) (t^2-2) := by
  rw [← physical_lift_iff hj ht e a]
  constructor
  · rintro ⟨S,_,r⟩
    exact ⟨S,fun x y => (eq x y) ▸ r x y⟩
  · rintro ⟨S,r⟩
    have red (x y) : Reduces V (S.chartGram a x y) (B x y) := by rw [eq]; exact r x y
    exact ⟨S,(standard_iff_reference red).mpr ⟨_,_,_,hj,ht,eq⟩,red⟩

theorem standard_reference (h : B ∈ StandardImage V a) : ReferenceChart a B := by
  obtain ⟨_,std,r⟩ := h
  exact reference_of_standard std r

theorem reference_cube (m : ReferenceChart a B) :
    ReferenceChart a (cubeChart B) ∧
      (cubeChart B ∈ StandardImage V a ↔ B ∉ StandardImage V a) := by
  obtain ⟨t,j,e,hj,ht,eq⟩ := m
  let f := frobenius (ResidueField V) 3
  have sj : (f j)^2 = -1 := by rw [← map_pow,hj,map_neg,map_one]
  have st : (f t)^2 - 2 = -(t^2-2) := by
    calc
      _ = f (t^2-2) := by rw [map_sub,map_pow,map_ofNat]
      _ = -(t^2-2) := by rw [show f (t^2-2) = (t^2-2)^3 by rfl,pow_succ,ht,neg_one_mul]
  have ts : ((f t)^2 - 2)^2 = -1 := by rw [st,neg_sq,ht]
  have q (x y) : cubeChart B x y = modelChart (f t) (f j) (e a) (e x) (e y) := by
    change f (B x y) = _
    rw [eq]
    exact map_path f t j (e a) (e x) (e y)
  refine ⟨⟨_,_,_,sj,ts,q⟩,?_⟩
  rw [image_iff_sign sj ts q,image_iff_sign hj ht eq,st]
  obtain ⟨s,r,sq⟩ := sqrt_five_three V
  constructor
  · intro hm hp
    have d := hm.unique hp
    have z : t^2-2 = 0 := by linear_combination d + (t^2-2)*Cert.three_zero (ResidueField V)
    rw [z,zero_pow (by decide : 2 ≠ 0)] at ht
    exact neg_ne_zero.mpr one_ne_zero ht.symm
  · intro h
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (sq.trans ht.symm) with eq'|eq'
    · exact (h (eq' ▸ r)).elim
    · rwa [← eq']

theorem reference_parts (m : ReferenceChart a B) :
    B ∈ StandardImage V a ∨ ∃ D ∈ StandardImage V a, cubeChart D = B := by
  by_cases hb : B ∈ StandardImage V a
  · exact Or.inl hb
  obtain ⟨m₁,h₁⟩ := reference_cube m
  obtain ⟨m₂,h₂⟩ := reference_cube m₁
  obtain ⟨_,h₃⟩ := reference_cube m₂
  refine Or.inr ⟨_,h₃.mpr fun h => (h₂.mp h) (h₁.mpr hb),?_⟩
  ext x y
  change ((((B x y)^3)^3)^3)^3 = B x y
  rw [← pow_mul,← pow_mul,← pow_mul]
  exact (reference_period m 4).mpr dvd_rfl x y

theorem cube_nonphysical (h : B ∈ StandardImage V a) (S : SIC)
    (red : ∀ i j, Reduces V (S.chartGram a i j) (cubeChart B i j)) : False := by
  obtain ⟨m,e⟩ := reference_cube (standard_reference h)
  exact e.mp ⟨S,(standard_iff_reference red).mpr m,red⟩ h

def referencePair (V : ValuationSubring ℂ) [CharP (ResidueField V) 3] (a : Label) :
    Bool × StandardImage V a → {B : Matrix Label Label (ResidueField V) // ReferenceChart a B}
  | (false,X) => ⟨X.val,standard_reference X.property⟩
  | (true,X) => ⟨cubeChart X.val,(reference_cube (standard_reference X.property)).1⟩

theorem referencePair_bijective (V : ValuationSubring ℂ) [CharP (ResidueField V) 3] (a : Label) :
    Function.Bijective (referencePair V a) := by
  have sep (X Y : StandardImage V a) (e : cubeChart X.val = Y.val) : False := by
    have m : cubeChart X.val ∈ StandardImage V a := e.symm ▸ Y.property
    exact (reference_cube (standard_reference X.property)).2.mp m X.property
  constructor
  · rintro ⟨b,X⟩ ⟨c,Y⟩ eq
    have val := congrArg Subtype.val eq
    cases b <;> cases c
    · exact Prod.ext rfl (Subtype.ext val)
    · exact (sep Y X val.symm).elim
    · exact (sep X Y val).elim
    · exact Prod.ext rfl (Subtype.ext (cubeChart_injective val))
  · rintro ⟨B,h⟩
    rcases reference_parts h with t|⟨D,s,rfl⟩
    · exact ⟨(false,⟨B,t⟩),rfl⟩
    · exact ⟨(true,⟨D,s⟩),rfl⟩

theorem reference_card (V : ValuationSubring ℂ) [CharP (ResidueField V) 3] (a : Label) :
    Nat.card {B : Matrix Label Label (ResidueField V) // ReferenceChart a B} = 871782912000 := by
  rw [← Nat.card_congr (Equiv.ofBijective _ (referencePair_bijective V a)),
    Nat.card_prod,standard_image_card,Nat.card_eq_fintype_card,Fintype.card_bool]

end Sic4.SIC

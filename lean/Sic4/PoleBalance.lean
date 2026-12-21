import Sic4.PoleClass
import Sic4.PoleBorder

/-! Scale one complete class by a largest internal entry. -/
noncomputable section
namespace Sic4.PoleClass
open IsLocalRing FourierTail
variable {K I J : Type} [Field K] {V : ValuationSubring K}
    {R : Reciprocal K (1/5)} {δ : K} [Fintype I] [Fintype J]

structure Balanced (A : Part R V δ I) where
  t : K
  D : I → I → ResidueField V
  tn : t ≠ 0
  integral : t ∈ V
  small : Reduces V (δ/t) 0
  dn : D ≠ 0
  red : ∀ i j, Reduces V (t * R.gram (A.label i) (A.label j)) (D i j)

theorem Part.nonempty (A : Part R V δ I) : Nonempty I :=
  Fintype.card_pos_iff.mp (lt_of_lt_of_le (by decide : 0 < 3) A.size)

theorem Part.balance (A : Part R V δ I) : Nonempty (Balanced A) := by
  letI := A.nonempty
  let f := fun p : I × I => R.gram (A.label p.1) (A.label p.2)
  obtain ⟨t,x,ht,hx,r⟩ := FourierPivot.normalize V f (fun _ => R.gram_ne _ _)
  let D := fun i j => x (i,j)
  have red (i j) : Reduces V (t * R.gram (A.label i) (A.label j)) (D i j) := by
    rw [mul_comm]
    exact r (i,j)
  have htV : t ∈ V := by
    let i := Classical.arbitrary I
    have H := (red i i).mem
    rwa [Reciprocal.gram,R.unit,mul_one] at H
  have hn : D ≠ 0 := fun h => hx (funext fun p => congrFun (congrFun h p.1) p.2)
  obtain ⟨i,j,hij⟩ : ∃ i j, D i j ≠ 0 := by
    by_contra! h
    exact hn (funext fun i => funext (h i))
  refine ⟨⟨t,D,ht,htV,?_,hn,red⟩⟩
  have hh := (A.small i j).div (red i j) hij
  rwa [mul_div_mul_right _ _ (R.gram_ne _ _),zero_div] at hh

variable {A : Part R V δ I} {B : Part R V δ J}

theorem Balanced.good [NeZero (2 : ResidueField V)] [NeZero (5 : ResidueField V)]
    (M : Balanced A)
    (hz : ∀ i i' j j', M.D i j*A.r i'*A.v j' - M.D i j'*A.r i'*A.v j -
        M.D i' j*A.r i*A.v j' + M.D i' j'*A.r i*A.v j = 0) : Good A := by
  letI := A.nonempty
  obtain ⟨H,red,diag,opp,border,upper⟩ := PoleBorder.unscale
    (G := fun i j => R.gram (A.label i) (A.label j)) (fun _ => R.unit _)
    (fun _ _ h => R.angle _ _ (A.label.injective.ne h)) A.rn A.vn
    M.tn M.integral M.dn M.red hz
  exact ⟨le_antisymm upper A.size,H,red,diag,opp,border⟩

theorem Connect.reverse [NeZero (5 : ResidueField V)] (ab : Connect A B)
    (nd : δ ≠ 0) (i : I) (j : J) :
    Reduces V (R.gram (B.label j) (A.label i) / δ) (5 * (A.r i * B.v j))⁻¹ := by
  have t : Reduces V 5 5 := by simpa using reduces_nat V 5
  have eq : R.gram (B.label j) (A.label i) / δ =
      (5 * (δ * R.gram (A.label i) (B.label j)))⁻¹ := by
    apply Eq.symm
    apply inv_eq_of_mul_eq_one_right
    have hp : R.gram (A.label i) (B.label j) * R.gram (B.label j) (A.label i) = 1/5 :=
      R.angle _ _ (ab.dis i j)
    calc
      _ = 5 * (R.gram (A.label i) (B.label j) * R.gram (B.label j) (A.label i)) := by field_simp
      _ = 1 := by rw [hp,R.forced_angle]
  rw [eq]
  exact (t.mul (ab.red i j)).inv (mul_ne_zero (NeZero.ne _) (mul_ne_zero (A.rn i) (B.vn j)))

/-- The diagonal rescaling of the second class leaves the reverse
rectangle bounded, with no restriction on its residue rank. -/
theorem Connect.lower [NeZero (5 : ResidueField V)] (ab : Connect A B) (nd : δ ≠ 0)
    (M : Balanced A) (N : Balanced B) (j : J) (i : I) :
    ∃ w, Reduces V (M.t*N.t/δ * R.gram (B.label j) (A.label i) * 1) w := by
  obtain ⟨u,hu⟩ := red_of_mem M.integral
  obtain ⟨v,hv⟩ := red_of_mem N.integral
  have H := (hu.mul hv).mul (ab.reverse nd i j)
  rw [mul_one,div_mul_eq_mul_div]
  rw [← mul_div_assoc] at H
  exact ⟨_, H⟩

end Sic4.PoleClass

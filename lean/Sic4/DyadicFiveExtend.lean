import Sic4.DyadicFive
import Sic4.DyadicFiveResidual
import Sic4.DyadicFiveResidue

/-! A five-label pivot determines every residue-one row at its marked edge. -/
namespace Sic4.Dyadic
open Matrix
variable {R F K : Type} [CommRing R] [IsDomain R] [NeZero (2:R)]
  [Field F] [CharP F 2] [Field K] [CharZero K]

omit [IsDomain R] [NeZero (2:R)] [CharZero K] in
private theorem marked_relation {f : R →+* K}
    (inj : Function.Injective f)
    (T : Matrix (Fin 16) (Fin 16) K) (q : K) (sq : q^2=5)
    (diag : ∀ i, T i i = q) (opp : ∀ i j, i ≠ j → T i j*T j i=1)
    (i : Fin 16) (H : Fin 16 → Fin 16 → R)
    (lift : ∀ x y, f (H x y) = markedArray T q i x y) (k x : Fin 16) :
    (4:R) ∣ H k x + H x k + H k x*H x k := by
  by_cases ki : k = i
  · subst k
    exact ⟨0,inj (by simp [lift,markedArray])⟩
  by_cases xi : x = i
  · subst x
    exact ⟨0,inj (by simp [lift,markedArray])⟩
  by_cases kx : k = x
  · subst x
    refine ⟨6,inj ?_⟩
    rw [map_add,map_add,map_mul,map_mul,lift,marked_diag T q sq diag opp _ _ ki,
      map_ofNat,map_ofNat]
    norm_num
  refine ⟨1,inj ?_⟩
  rw [map_add,map_add,map_mul,map_mul,map_one,mul_one,lift,lift,map_ofNat]
  exact marked_opposite T q sq opp i k x ki xi kx

/-- At every simultaneous zero of the two contact multipliers,
the entire pair of residue lists has a single binary coefficient. -/
theorem five_extend (φ : R →+* F) (ker : ∀ z, φ z = 0 → (2:R) ∣ z)
    (units : ∀ z, φ z ≠ 0 → IsUnit z)
    (f : R →+* K) (inj : Function.Injective f)
    (T : Matrix (Fin 16) (Fin 16) K) (q : K) (sq : q ^ 2 = 5)
    (diag : ∀ i, T i i = q)
    (opp : ∀ i j, i ≠ j → T i j * T j i = 1)
    (i : Fin 16) (D : FiveData φ f)
    (arr : D.H = markedArray T q i)
    (k : Fin 16) (ki : k ≠ i) (ak : D.α k=0) (bk : D.β k=0) :
    ∃ t : F, t^2=t ∧ ∀ x, ∃ c d : R, D.H k x = f c ∧ D.H x k = f d ∧
        φ c = D.α x*t ∧ φ d = D.β x*t := by
  choose H lift using five_integral ker units inj D
  have law (x y) : (4:R) ∣ H x y + H y x + H x y*H y x :=
    marked_relation inj T q sq diag opp i H (fun a b => by rw [lift,arr]) x y
  have hz : φ (H k k) = 0 := by
    have e : H k k = 2*2 := by
      apply inj
      rw [lift,arr,marked_diag T q sq diag opp _ _ ki,map_mul,map_ofNat]
      ring
    simp [e,map_ofNat,CharTwo.two_eq_zero]
  have rc (x j) : H (D.l j) x = D.col x j := inj ((lift _ _).trans (D.fc _ _))
  have rr (x j) : H x (D.l j) = D.row x j := inj ((lift _ _).trans (D.fr _ _))
  have sym (j) : ∃ t, D.row k j - D.col k j = 4*t := by
    obtain ⟨a,ha⟩ := ker (D.col k j) (by rw [D.rc,ak,zero_mul])
    obtain ⟨b,hb⟩ := ker (D.row k j) (by rw [D.rr,bk,zero_mul])
    obtain ⟨d,hd⟩ := law k (D.l j)
    rw [rr,rc,hb,ha] at hd
    exact ⟨d-b*a-a,by rw [hb,ha]; linear_combination hd⟩
  have rel (x y) : φ (H x y) + φ (H y x) + φ (H x y)*φ (H y x) = 0 := by
    obtain ⟨d,hd⟩ := law x y
    rw [show (4:R) = 2*2 by ring] at hd
    simpa [map_ofNat,CharTwo.two_eq_zero] using congrArg φ hd
  have ab := rel (D.l D.s) D.x
  rw [rc,rr,D.rc,D.rr,D.zs,mul_one,mul_one] at ab
  obtain ⟨p,r,nr,ps,red⟩ := five_first ker inj D
  obtain ⟨W,form,rk,bl,wl,wr,left,right⟩ := five_residual ker inj D p r red H lift
  have van := residual_zero ker D p r nr ps red H W k ak bk hz sym
    form rk bl wl wr left right
  obtain ⟨t,bt,ht⟩ := five_residue ker D p r nr ps red H W form k ak bk sym van (rel k) ab
  exact ⟨t,bt,fun x => ⟨_,_,(lift k x).symm,(lift x k).symm,ht x⟩⟩

end Sic4.Dyadic

import Sic4.DyadicFiveExtend
import Sic4.DyadicSevenLink

/-! No six vertices in a binary component over an unramified dyadic valuation ring. -/
namespace Sic4.Dyadic
open Matrix
variable {R F K : Type} [CommRing R] [IsDomain R] [NeZero (2:R)]
  [Field F] [CharP F 2] [Field K] [CharZero K]

/-- Six different vertices in the union of the neighborhoods of
the endpoints of a binary edge are impossible. No pole is assumed. -/
theorem binary_no_six (φ : R →+* F) (ker : ∀ z, φ z = 0 → (2:R) ∣ z)
    (units : ∀ z, φ z ≠ 0 → IsUnit z)
    (f : R →+* K) (inj : Function.Injective f)
    (T : Matrix (Fin 16) (Fin 16) K) (q : K) (sq : q ^ 2 = 5)
    (rank : T.rank ≤ 4) (diag : ∀ i, T i i = q)
    (opp : ∀ i j, i ≠ j → T i j * T j i = 1)
    (comp : ∀ a b : R, a ∣ b ∨ b ∣ a)
    (i j : Fin 16) (b : Binary φ f T q i j)
    (p : Fin 6 → Fin 16) (hp : Function.Injective p)
    (inside : ∀ a, Binary φ f T q i (p a) ∨ Binary φ f T q j (p a)) : False := by
  obtain ⟨D,hD,mark⟩ := five_data φ ker units f inj T q sq rank diag opp i j b p hp inside
  obtain ⟨ij,y,u,hy,yy⟩ := b
  obtain ⟨z,v,hz,zz,inv⟩ := binary_reverse φ units f T q sq diag opp i j ij y u hy yy
  obtain ⟨Y,_,_,_,_,_,hi,_,_,ss,_⟩ := binary_lifts φ ker units f inj T q sq diag opp i j ij y u hy yy
  have yi := (ss i).mp hi
  have zi : φ (z i) = 1 := by simpa [yi] using inv i
  have coeff (x : Fin 16) : D.α x = φ (z x)-1 ∧ D.β x = φ (y x)-1 := by
    obtain ⟨c,d,hc,hd,pc,pd⟩ := marked_columns φ f T q i j ij.symm z y hz hy zi yi x
    have sc := D.fc x D.s
    have sr := D.fr x D.s
    rw [mark,hD,hc] at sc
    rw [mark,hD,hd] at sr
    rw [← pc,← pd,inj sc,inj sr,D.rc,D.rr,D.zs,mul_one,mul_one]
    exact ⟨rfl,rfl⟩
  apply seven_link φ ker units f inj T q sq rank diag opp comp i j ij y z u v hy hz yy zz inv
  intro k ki yk
  have zk : φ (z k) = 1 := by simpa [yk] using inv k
  have ak : D.α k = 0 := by rw [(coeff k).1,zk,sub_self]
  have bk : D.β k = 0 := by rw [(coeff k).2,yk,sub_self]
  obtain ⟨t,tb,ht⟩ := five_extend φ ker units f inj T q sq diag opp i D hD k ki ak bk
  refine ⟨t,tb,?_,?_⟩
  · intro kj
    obtain ⟨c,_,hc,_,pc,_⟩ := ht D.x
    rw [kj,← mark,D.fc] at hc
    rw [← inj hc,D.rc,D.zs] at pc
    exact (mul_left_cancel₀ D.ax pc).symm
  · intro x
    rw [← hD,← (coeff x).1,← (coeff x).2]
    exact ht x

end Sic4.Dyadic

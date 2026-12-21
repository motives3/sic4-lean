import Sic4.DyadicFivePick
import Sic4.DyadicFiveArray
import Sic4.DyadicFiveContacts
import Sic4.DyadicFiveFirst
import Sic4.DyadicFiveSecond
import Sic4.DyadicFivePole

/-! Six labels in a binary component force an integral chart at the mark. -/
namespace Sic4.Dyadic
open Matrix
variable {R F K : Type} [CommRing R] [IsDomain R] [NeZero (2:R)]
  [Field F] [CharP F 2] [Field K] [CharZero K]

/-- Extract the five nonmarked labels from the two neighborhoods.
The exterior rows and columns are obtained simultaneously. -/
theorem five_data (φ : R →+* F) (ker : ∀ z, φ z = 0 → (2:R) ∣ z)
    (units : ∀ z, φ z ≠ 0 → IsUnit z)
    (f : R →+* K) (inj : Function.Injective f)
    (T : Matrix (Fin 16) (Fin 16) K) (q : K) (sq : q ^ 2 = 5)
    (rank : T.rank ≤ 4) (diag : ∀ i, T i i = q)
    (opp : ∀ i j, i ≠ j → T i j * T j i = 1)
    (i j : Fin 16) (b : Binary φ f T q i j)
    (p : Fin 6 → Fin 16) (hp : Function.Injective p)
    (inside : ∀ a, Binary φ f T q i (p a) ∨ Binary φ f T q j (p a)) :
    ∃ D : FiveData φ f, D.H = markedArray T q i ∧ D.l D.s = j := by
  obtain ⟨l,el,li,mem,s,ls⟩ := five_pick i j b.1
    (fun x => Binary φ f T q i x ∨ Binary φ f T q j x)
    (.inr (binary_symm φ units f T q sq diag opp _ _ b)) (.inl b) p hp inside
  obtain ⟨ij,y,u,hy,yy⟩ := b
  obtain ⟨z,v,hz,zz,inv⟩ := binary_reverse φ units f T q sq diag opp i j ij y u hy yy
  have data := fun k => five_contacts φ ker units f inj T q sq rank diag opp
    i j ij y z u v hy hz yy zz inv (l k) (li k) (mem k)
  choose a b e be es ha hb ra rb using fun k => (data k).2.2
  obtain ⟨Y,_,_,_,_,_,hi,_,_,ss,_⟩ := binary_lifts φ ker units f inj T q sq diag opp i j ij y u hy yy
  have yi := (ss i).mp hi
  have zi : φ (z i) = 1 := by simpa [yi] using inv i
  have ai (k) : φ (a k i) = 1 := by simpa [zi,sub_eq_zero] using ra k i
  have bi (k) : φ (b k i) = 1 := by simpa [yi,sub_eq_zero] using rb k i
  choose col row fc fr pc pr using fun x k => marked_columns φ f T q i (l k) (li k)
    (a k) (b k) (ha k) (hb k) (ai k) (bi k) x
  have lift (k x : Fin 5) : ∃ d, markedArray T q i (l k) (l x) = f d ∧ φ d = 0 := by
    refine ⟨_,fc (l x) k,?_⟩
    rw [pc,ra,(data x).2.1,sub_self,zero_mul]
  obtain ⟨G,blk,dg,op⟩ := marked_internal φ ker f inj T q sq diag opp i l el li lift
  obtain ⟨x,hx⟩ := yy.2.2.2
  have ny : φ (y x) ≠ 1 := by rw [hx]; exact yy.2.1
  have xi : x ≠ i := fun h => ny (h.symm ▸ yi)
  have nz : φ (z x) ≠ 1 := by
    intro eq
    exact ny (by simpa [eq] using inv x)
  have nq : q ≠ 0 := by intro eq; rw [eq] at sq; norm_num at sq
  refine ⟨{ H := markedArray T q i, rank := marked_array_rank T rank i q nq (diag _) opp
            l := l, G := G, blk := blk, diag := dg, opp := op, z := e, bin := be
            s := s, zs := es s ls, col := col, row := row, fc := fc, fr := fr
            α := fun w => φ (z w)-1, β := fun w => φ (y w)-1
            rc := fun w k => (pc w k).trans (ra k w)
            rr := fun w k => (pr w k).trans (rb k w)
            x := x, ax := sub_ne_zero.mpr nz, bx := sub_ne_zero.mpr ny
            xx := marked_diag T q sq diag opp i x xi }, rfl,ls⟩

theorem five_integral {φ : R →+* F} {f : R →+* K}
    (ker : ∀ z, φ z = 0 → (2:R) ∣ z) (units : ∀ z, φ z ≠ 0 → IsUnit z)
    (inj : Function.Injective f) (D : FiveData φ f) (x y : Fin 16) :
    ∃ v, f v = D.H x y := by
  by_contra! out
  obtain ⟨p,r,nr,ps,red⟩ := five_first ker inj D
  exact five_second φ ker D.G D.diag D.opp p D.z D.bin red r D.s nr D.zs ps
    (five_pole ker units D p r nr ps red x y out)

/-- A pole at the mark excludes even six members of the two neighborhoods. -/
theorem no_six_at_pole (φ : R →+* F) (ker : ∀ z, φ z = 0 → (2:R) ∣ z)
    (units : ∀ z, φ z ≠ 0 → IsUnit z)
    (f : R →+* K) (inj : Function.Injective f)
    (T : Matrix (Fin 16) (Fin 16) K) (q : K) (sq : q ^ 2 = 5)
    (rank : T.rank ≤ 4) (diag : ∀ i, T i i = q)
    (opp : ∀ i j, i ≠ j → T i j * T j i = 1)
    (i j : Fin 16) (b : Binary φ f T q i j)
    (p : Fin 6 → Fin 16) (hp : Function.Injective p)
    (inside : ∀ a, Binary φ f T q i (p a) ∨ Binary φ f T q j (p a))
    (pole : ∃ k x, i ≠ k ∧ k ≠ x ∧ i ≠ x ∧ ∀ v, f v ≠ edge T q i k x) : False := by
  obtain ⟨D,hD,_⟩ := five_data φ ker units f inj T q sq rank diag opp i j b p hp inside
  obtain ⟨k,x,ik,_,ix,out⟩ := pole
  obtain ⟨w,hw⟩ := five_integral ker units inj D x k
  apply out (w+1)
  simp only [map_add,map_one,hw,hD,markedArray,of_apply,ix.symm,ik.symm,or_self,
    if_false,sub_add_cancel,edge]
  ring

end Sic4.Dyadic

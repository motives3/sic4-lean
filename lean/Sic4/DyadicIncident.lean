import Sic4.DyadicCells
import Sic4.DyadicAdjacentDiv
import Sic4.DyadicMaskLift
import Sic4.DyadicCommonSplit
import Sic4.DyadicClosing

/-! Synchronization of two incident binary edges. -/
namespace Sic4.Dyadic
open Finset
variable {R F K : Type} [CommRing R] [IsDomain R] [NeZero (2 : R)] [Field F] [CharP F 2]
  [Field K] [CharZero K]

/-- The partitions on two consecutive edges coincide, their nonidentity
residues are reciprocal, and the closing edge has constant residue. -/
theorem incident_split (φ : R →+* F) (units : ∀ z, φ z ≠ 0 → IsUnit z)
    (f : R →+* K) (inj : Function.Injective f)
    (T : Matrix (Fin 16) (Fin 16) K) (q : K) (sq : q ^ 2 = 5)
    (rank : T.rank ≤ 4) (diag : ∀ i, T i i = q)
    (opp : ∀ i j, i ≠ j → T i j * T j i = 1)
    (i j k : Fin 16) (ij : i ≠ j) (jk : j ≠ k) (ik : i ≠ k)
    (s t r l : Finset (Fin 16))
    (ds : Disjoint s t) (us : s ∪ t = univ) (dr : Disjoint r l) (ur : r ∪ l = univ)
    (hi : i ∈ s) (hj : j ∈ s) (hj' : j ∈ r) (hk : k ∈ r) (nt : t.Nonempty) (nl : l.Nonempty)
    (u v : R) (du : φ u ≠ 1) (dv : φ v ≠ 1) (nu : φ u ≠ 0) (nv : φ v ≠ 0)
    (a b c d : Fin 16 → R)
    (ha : ∀ x ∈ s, f (1+2*a x) = edge T q i j x)
    (hb : ∀ x ∈ t, f (u*(1+2*b x)) = edge T q i j x)
    (hc : ∀ x ∈ r, f (1+2*c x) = edge T q j k x)
    (hd : ∀ x ∈ l, f (v*(1+2*d x)) = edge T q j k x) :
    s = r ∧ t = l ∧ φ u * φ v = 1 ∧
    ∀ x, ∃ z : R, f z = edge T q k i x ∧ φ z = 1 := by
  obtain ⟨cs,ct,_⟩ := two_edge φ units f inj T q sq rank diag opp i j ij
    s t ds us hi hj nt u du nu a b ha hb
  obtain ⟨cr,_⟩ := two_edge φ units f inj T q sq rank diag opp j k jk
    r l dr ur hj' hk nl v dv nv c d hc hd
  obtain ⟨A,B,p,g,h,m,fa,fb,fy,fs,ft⟩ := mask_lift φ units f T q sq diag opp
    i j ij s t ds us u du nu a b ha hb
  obtain ⟨C,D,p',g',h',m',fc,fd,fz,fr,fl⟩ := mask_lift φ units f T q sq diag opp
    j k jk r l dr ur v dv nv c d hc hd
  obtain ⟨sa,tb,ab⟩ := complementary s t us A B fs ft
  obtain ⟨rc,ld,cd⟩ := complementary r l ur C D fr fl
  have cov (x : Fin 16) : x ∈ s ∨ x ∈ t := mem_union.mp (by rw [us]; exact mem_univ x)
  have ex : ∃ e : R, φ e ≠ 0 ∧ f e = edge T q i j k := by
    rcases cov k with ks|kt
    · exact ⟨_, by simp [map_ofNat,CharTwo.two_eq_zero], ha k ks⟩
    · exact ⟨_, by simp [map_ofNat,CharTwo.two_eq_zero,nu], hb k kt⟩
  obtain ⟨e,ne,he⟩ := ex
  obtain ⟨mix,square⟩ := adjacent_div φ units f inj T q sq rank diag opp i j k ij jk ik e ne he
  obtain ⟨es,et⟩ := masks_coincide φ s t r l ds us dr ur cs ct cr
    ⟨j,mem_inter.mpr ⟨hj,hj'⟩⟩ u v du dv A B C D sa tb rc ld ab cd
    (mix A C p g p' g' fa fc) (mix A D p g h' m' fa fd)
    (mix B C h m p' g' fb fc) (mix B D h m h' m' fb fd)
    (square _ (by intro x; rw [map_mul,fy,fz]))
  subst r
  subst l
  obtain ⟨w,uw⟩ := (units (u*v) (by rw [map_mul]; exact mul_ne_zero nu nv)).exists_right_inv
  obtain ⟨y,hy⟩ := closing_lift φ units f T q sq diag opp i j k ij jk ik
    s 1 1 1 (a k) (by simp) (ha k hk) a c
    (by simpa only [one_mul] using ha) (by simpa only [one_mul] using hc)
  simp only [one_mul] at hy
  obtain ⟨z,hz⟩ := closing_lift φ units f T q sq diag opp i j k ij jk ik
    t u v w (a k) uw (ha k hk) b d hb hd
  have inv : φ u * φ v * φ w = 1 := by rw [← map_mul, ← map_mul, uw, map_one]
  have hw : φ w = 1 := by
    by_contra dw
    exact no_common_split φ units f inj T q sq rank diag opp i j k ij jk ik
      s t ds us hi hj hk nt u v w du dv dw nu nv (right_ne_zero_of_mul_eq_one inv)
      a c y b d z ha hc hy hb hd hz
  rw [hw, mul_one] at inv
  refine ⟨rfl,rfl,inv,?_⟩
  intro x
  rcases cov x with xs|xt
  · exact ⟨_,hy x xs,by simp [map_ofNat,CharTwo.two_eq_zero]⟩
  · exact ⟨_,hz x xt,by simp [map_ofNat,CharTwo.two_eq_zero,hw]⟩

end Sic4.Dyadic

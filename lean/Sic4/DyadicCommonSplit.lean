import Sic4.DyadicSkewDelta
import Sic4.DyadicSelectLift
import Sic4.DyadicSelectDot
import Sic4.DyadicCycle
import Sic4.DyadicPolar

/-! No common split into two residue classes on all three edges. -/
namespace Sic4.Dyadic
open Finset
variable {R F K : Type} [CommRing R] [IsDomain R] [NeZero (2 : R)] [Field F] [CharP F 2]
  [Field K] [CharZero K]

/-- A triangle with the same nontrivial two-class partition on all its
edges cannot occur. Only the displayed congruences modulo (2) are needed,
even at ramified places. -/
theorem no_common_split (φ : R →+* F) (units : ∀ z, φ z ≠ 0 → IsUnit z)
    (f : R →+* K) (inj : Function.Injective f)
    (T : Matrix (Fin 16) (Fin 16) K) (q : K) (sq : q ^ 2 = 5)
    (rank : T.rank ≤ 4) (diag : ∀ i, T i i = q)
    (opp : ∀ i j, i ≠ j → T i j * T j i = 1)
    (i j k : Fin 16) (ij : i ≠ j) (jk : j ≠ k) (ik : i ≠ k)
    (s t : Finset (Fin 16)) (dis : Disjoint s t) (all : s ∪ t = univ)
    (hi : i ∈ s) (hj : j ∈ s) (hk : k ∈ s) (nt : t.Nonempty)
    (u v w : R) (du : φ u ≠ 1) (dv : φ v ≠ 1) (dw : φ w ≠ 1)
    (nu : φ u ≠ 0) (nv : φ v ≠ 0) (nw : φ w ≠ 0)
    (p r l a b c : Fin 16 → R)
    (hp : ∀ x ∈ s, f (1+2*p x) = edge T q i j x)
    (hr : ∀ x ∈ s, f (1+2*r x) = edge T q j k x)
    (hl : ∀ x ∈ s, f (1+2*l x) = edge T q k i x)
    (ha : ∀ x ∈ t, f (u*(1+2*a x)) = edge T q i j x)
    (hb : ∀ x ∈ t, f (v*(1+2*b x)) = edge T q j k x)
    (hc : ∀ x ∈ t, f (w*(1+2*c x)) = edge T q k i x) : False := by
  obtain ⟨_,card,_,sa,_,pa⟩ := two_edge φ units f inj T q sq rank diag opp
    i j ij s t dis all hi hj nt u du nu p a hp ha
  obtain ⟨_,_,_,sb,_,pb⟩ := two_edge φ units f inj T q sq rank diag opp
    j k jk s t dis all hj hk nt v dv nv r b hr hb
  obtain ⟨_,_,_,sc,_,pc⟩ := two_edge φ units f inj T q sq rank diag opp
    k i ik.symm s t dis all hk hi nt w dw nw l c hl hc
  obtain ⟨h,x,ax,xs,xt⟩ := select_edge φ units f T q sq diag opp i j ij
    s t dis all u du nu p a hp ha
  obtain ⟨g,y,by',ys,yt⟩ := select_edge φ units f T q sq diag opp j k jk
    s t dis all v dv nv r b hr hb
  obtain ⟨m,z,cz,zs,zt⟩ := select_edge φ units f T q sq diag opp k i ik.symm
    s t dis all w dw nw l c hl hc
  obtain ⟨d,const⟩ := cycle_const φ f inj T q sq diag opp i j k ij jk ik t
    (disjoint_left.mp dis hi) (disjoint_left.mp dis hj) (disjoint_left.mp dis hk)
    u v w nu nv nw a b c ha hb hc
  rw [map_sum] at sa sb sc
  rw [pairs_map] at pa pb pc
  apply triangle_pairs t card _ _ _ d const sa sb sc pa pb pc
  exact select_dot φ f inj s t dis all _ _ _ x y z a b c ax by' cz xs ys zs xt yt zt
    (skew_delta φ units f T q sq rank diag opp i j k ij jk ik h g m
      (p k) (r i) (l j) (hp k hk) (hr i hi) (hl j hj))

end Sic4.Dyadic

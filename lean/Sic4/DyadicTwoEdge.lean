import Sic4.DyadicDigits
import Sic4.DyadicLift
import Sic4.DyadicEdgeMoments
import Sic4.DyadicPairs

/-! The two-class theorem from the original reciprocal array. -/
namespace Sic4.Dyadic
open Finset
variable {R F K : Type} [CommRing R] [IsDomain R] [NeZero (2 : R)] [Field F] [CharP F 2]
  [Field K] [CharZero K]

/-- No condition on the ramification index. The entries in a given
part must agree modulo the ideal (2), and the two leading units
must remain distinct in the residue field. -/
theorem two_edge (φ : R →+* F) (units : ∀ z, φ z ≠ 0 → IsUnit z)
    (f : R →+* K) (inj : Function.Injective f)
    (T : Matrix (Fin 16) (Fin 16) K) (q : K) (sq : q ^ 2 = 5)
    (rank : T.rank ≤ 4) (diag : ∀ i, T i i = q)
    (opp : ∀ i j, i ≠ j → T i j * T j i = 1)
    (i j : Fin 16) (ij : i ≠ j)
    (s t : Finset (Fin 16)) (dis : Disjoint s t) (all : s ∪ t = univ)
    (hi : i ∈ s) (hj : j ∈ s) (nt : t.Nonempty)
    (u : R) (diff : φ u ≠ 1) (nz : φ u ≠ 0)
    (a b : Fin 16 → R)
    (hs : ∀ x ∈ s, f (1+2*a x) = q*T i x*T x j*T j i)
    (ht : ∀ x ∈ t, f (u*(1+2*b x)) = q*T i x*T x j*T j i) :
    s.card = 8 ∧ t.card = 8 ∧ φ (∑ x ∈ s, a x) = 0 ∧ φ (∑ x ∈ t, b x) = 0 ∧
    φ (pairs s a) = 1 ∧ φ (pairs t b) = 1 := by
  obtain ⟨v,uv⟩ := (units _ nz).exists_right_inv
  obtain ⟨c,hc,ps⟩ := reverse_lift φ units f T q sq diag opp i j ij 1 1 (one_mul 1) s a
    (by simpa only [one_mul] using hs)
  obtain ⟨d,hd,pt⟩ := reverse_lift φ units f T q sq diag opp i j ij u v uv t b ht
  simp only [one_mul] at hc
  obtain ⟨one,sqr⟩ := partition_moments f inj s t dis all u a b _ hs ht
    (edge_moments T q sq rank diag opp i j ij)
  obtain ⟨rev,sqr'⟩ := partition_moments f inj s t dis all v c d _ hc hd
    (edge_moments T q sq rank diag opp j i ij.symm)
  obtain ⟨ac,hac⟩ := reverse_deviation φ s a c _ ps
  obtain ⟨bd,hbd⟩ := reverse_deviation φ t b d _ pt
  have size : s.card + t.card = 16 := by
    rw [← card_union_of_disjoint dis, all, card_univ, Fintype.card_fin]
  obtain ⟨cs,ct,sa,sb⟩ := two_counts φ s.card t.card (card_pos.mpr ⟨i,hi⟩)
    (card_pos.mpr nt) size u v _ _ _ _ _ _ uv diff one rev sqr
    (by rw [map_sum,map_sum]; exact sum_congr rfl ac)
    (by rw [map_sum,map_sum]; exact sum_congr rfl bd)
    (sum_sq_mod φ s a) (sum_sq_mod φ t b)
  refine ⟨cs,ct,sa,sb,?_⟩
  simp only [cs,ct,Nat.cast_ofNat] at one rev sqr sqr'
  obtain ⟨x,y,z,w,ax,by',cz,dw⟩ := sum_halves φ units u v _ _ _ _ uv diff one rev
    (even_join s _ _ _ ps) (even_join t _ _ _ pt)
  have ex := hac x z ax cz (endpoint_zero φ s i j cs (iff_of_true hi hj))
  have ey := hbd y w by' dw (endpoint_zero φ t i j ct
    (iff_of_false (disjoint_left.mp dis hi) (disjoint_left.mp dis hj)))
  have inv : φ u * φ v = 1 := by rw [← map_mul,uv,map_one]
  have nv : φ v ≠ 0 := right_ne_zero_of_mul_eq_one inv
  obtain ⟨p,hp⟩ := divided_moments φ u _ _ _ _ _ _ x y nz ax by'
    (sum_square_pairs s a) (sum_square_pairs t b) one sqr
  obtain ⟨p',hp'⟩ := divided_moments φ v _ _ _ _ _ _ z w nv cz dw
    (sum_square_pairs s c) (sum_square_pairs t d) rev sqr'
  rw [← pairs_congr φ s a c ac, ← pairs_congr φ t b d bd] at hp'
  have r := log_second_sums ((φ u)^2) ((φ v)^2) _ _ _ _ _ _
    (by rw [← mul_pow, inv, one_pow]) (residue_sq_ne _ diff) p p' ex.symm
    (by rw [← ey]; linear_combination -(φ v)*(φ y)*inv) hp hp'
  exact r.2.2

end Sic4.Dyadic

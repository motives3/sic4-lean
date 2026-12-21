import Sic4.DyadicMask
import Sic4.DyadicMaskArithmetic

/-! Synchronizing two partitions by the square sum on their four intersections. -/
namespace Sic4.Dyadic
open Finset
variable {R F : Type} [CommRing R] [IsDomain R] [NeZero (2:R)] [Field F] [CharP F 2]

def Supported (s : Finset (Fin 16)) (A : Fin 16 → R) : Prop :=
  (∀ i ∈ s, ∃ d : R, A i = 1+2*d) ∧ (∀ i, i ∉ s → ∃ d : R, A i = 4*d)

omit [IsDomain R] [NeZero (2:R)] in
theorem complementary (s t : Finset (Fin 16)) (all : s ∪ t = univ)
    (A B : Fin 16 → R)
    (hs : ∀ i ∈ s, (∃ d : R, A i = 1+2*d) ∧ (∃ d : R, B i = 4*d))
    (ht : ∀ i ∈ t, (∃ d : R, B i = 1+2*d) ∧ (∃ d : R, A i = 4*d)) :
    Supported s A ∧ Supported t B ∧ ∀ i, (4:R) ∣ A i * B i := by
  have cov (i : Fin 16) : i ∈ s ∨ i ∈ t :=
    mem_union.mp (by rw [all]; exact mem_univ i)
  refine ⟨⟨fun i hi => (hs i hi).1,fun i hi => (ht i ((cov i).resolve_left hi)).2⟩,
    ⟨fun i hi => (ht i hi).1,fun i hi => (hs i ((cov i).resolve_right hi)).2⟩,?_⟩
  intro i
  rcases cov i with h|h
  · exact dvd_mul_of_dvd_right (hs i h).2 _
  · exact dvd_mul_of_dvd_left (ht i h).2 _

theorem cell_square (φ : R →+* F) {s r : Finset (Fin 16)} {A C : Fin 16 → R}
    (sa : Supported s A) (rc : Supported r C) (sum : (4:R) ∣ ∑ i, A i * C i) :
    ∃ e : R, φ e = 0 ∧ (∑ i, (A i*C i)^2) = ((s ∩ r).card : R) + 4*e := by
  apply mask_square φ (s ∩ r) (fun i => A i * C i) _ _ sum
  · intro i hi
    obtain ⟨x,hx⟩ := sa.1 i (mem_inter.mp hi).1
    obtain ⟨y,hy⟩ := rc.1 i (mem_inter.mp hi).2
    exact ⟨x+y+2*x*y,by dsimp only; rw [hx,hy]; ring⟩
  · intro i hi
    by_cases h : i ∈ s
    · exact dvd_mul_of_dvd_right (rc.2 i (fun hr => hi (mem_inter.mpr ⟨h,hr⟩))) _
    · exact dvd_mul_of_dvd_left (sa.2 i h) _

private theorem cells_card (s r l : Finset (Fin 16)) (dis : Disjoint r l)
    (all : r ∪ l = univ) (cs : s.card = 8) :
    (s ∩ r).card + (s ∩ l).card = 8 := by
  have d : Disjoint (s ∩ r) (s ∩ l) := disjoint_left.mpr fun _ h h' =>
    disjoint_left.mp dis (mem_inter.mp h).2 (mem_inter.mp h').2
  rw [← card_union_of_disjoint d, ← inter_union_distrib_left, all, inter_univ, cs]

theorem masks_coincide (φ : R →+* F)
    (s t r l : Finset (Fin 16)) (ds : Disjoint s t) (us : s ∪ t = univ)
    (dr : Disjoint r l) (ur : r ∪ l = univ)
    (cs : s.card = 8) (ct : t.card = 8) (cr : r.card = 8)
    (hit : (s ∩ r).Nonempty)
    (u v : R) (du : φ u ≠ 1) (dv : φ v ≠ 1)
    (A B C D : Fin 16 → R)
    (sa : Supported s A) (tb : Supported t B) (rc : Supported r C) (ld : Supported l D)
    (ab : ∀ i, (4:R) ∣ A i*B i) (cd : ∀ i, (4:R) ∣ C i*D i)
    (ac : (4:R) ∣ ∑ i, A i*C i) (ad : (4:R) ∣ ∑ i, A i*D i)
    (bc : (4:R) ∣ ∑ i, B i*C i) (bd : (4:R) ∣ ∑ i, B i*D i)
    (div : (8:R) ∣ ∑ i, ((A i+u*B i)*(C i+v*D i))^2) :
    s = r ∧ t = l := by
  obtain ⟨a,za,ha⟩ := cell_square φ sa rc ac
  obtain ⟨b,zb,hb⟩ := cell_square φ sa ld ad
  obtain ⟨c,zc,hc⟩ := cell_square φ tb rc bc
  obtain ⟨d,zd,hd⟩ := cell_square φ tb ld bd
  have ns := cells_card s r l dr ur cs
  have nt := cells_card t r l dr ur ct
  have nr := cells_card r s t ds us cr
  rw [inter_comm r s,inter_comm r t] at nr
  have same : (t ∩ l).card = (s ∩ r).card := by omega
  have us' : ((s ∩ r).card:R) + ((s ∩ l).card:R) = 8 := by simpa using congrArg (fun m : ℕ => (m:R)) ns
  have ur' : ((s ∩ r).card:R) + ((t ∩ r).card:R) = 8 := by simpa using congrArg (fun m : ℕ => (m:R)) nr
  obtain ⟨k,hk⟩ := mixed_square u v A B C D ab cd div
  rw [ha,hb,hc,hd,same] at hk
  have eight := eight_of_residue φ (s ∩ r).card u v (a+v^2*b+u^2*c+u^2*v^2*d)
    du dv (by simp [za,zb,zc,zd]) ⟨k-v^2-u^2, by linear_combination hk - v^2*us' - u^2*ur'⟩
  have pos := card_pos.mpr hit
  have size : (s ∩ r).card = 8 := by omega
  have es : s ∩ r = s := eq_of_subset_of_card_le inter_subset_left (by omega)
  have er : s ∩ r = r := eq_of_subset_of_card_le inter_subset_right (by omega)
  have e := es.symm.trans er
  subst r
  refine ⟨rfl, ?_⟩
  ext i
  have x : i ∈ s ∨ i ∈ t := mem_union.mp (by rw [us]; exact mem_univ _)
  have y : i ∈ s ∨ i ∈ l := mem_union.mp (by rw [ur]; exact mem_univ _)
  exact ⟨fun ht => y.resolve_left (fun h => disjoint_left.mp ds h ht),
    fun hl => x.resolve_left (fun h => disjoint_left.mp dr h hl)⟩

end Sic4.Dyadic

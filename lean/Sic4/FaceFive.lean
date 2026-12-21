import Sic4.SkewUnique
import Sic4.FaceAnchor

/-! A signed comparison of two SICs always has a homogeneous
five-set. Everything here, including the packing bound on skew
quartets, is independent of any hypothesis on symmetries. -/
namespace Sic4.SIC
open Finset TwoGraph
open scoped Classical

variable {S T : SIC}

private theorem skew_last (S : SIC) {a i j k : Label}
    (ai : a ≠ i) (aj : a ≠ j) (ak : a ≠ k)
    (u : (S.triple a i j).re = 0) (v : (S.triple a j k).re = 0)
    (w : (S.triple a k i).re = 0) : (S.triple i j k).re = 0 := by
  have eq : S.triple a i j * S.triple a j k * S.triple a k i =
      S.triple i j k * (1/5 * (1/5 * (1/5))) := by
    have e (x) (hx : a ≠ x) : overlap (S.v a) (S.v x) * overlap (S.v x) (S.v a) = 1/5 :=
      (S.overlap_reciprocal a x).trans (if_neg hx)
    rw [← e i ai]
    have p := e i ai
    unfold triple
    calc
      _ = (overlap (S.v i) (S.v j) * overlap (S.v j) (S.v k) * overlap (S.v k) (S.v i)) *
          ((overlap (S.v a) (S.v i) * overlap (S.v i) (S.v a)) *
          ((overlap (S.v a) (S.v j) * overlap (S.v j) (S.v a)) *
          (overlap (S.v a) (S.v k) * overlap (S.v k) (S.v a)))) := by ring
      _ = _ := by rw [e j aj,e k ak,p]
  have h := congrArg Complex.re eq
  norm_num [Complex.mul_re,Complex.mul_im,u,v,w,Complex.div_re,Complex.div_im] at h
  linarith

theorem TriangleSigns.rich_skew (h : S.TriangleSigns T)
    (no : NoFive (S.faceColor T)) {q : Finset Label}
    (hq : q ∈ rich (S.faceColor T)) : S.SkewSet q := by
  intro i hi j hj k hk ij ik jk
  let L := (corners (S.faceColor T) true).filter fun t => t ⊆ q
  have sz := (mem_quartets.mp (mem_filter.mp hq).1).1
  have sub : L ⊆ q.powersetCard 3 := by
    intro t ht
    obtain ⟨m,s⟩ := mem_filter.mp ht
    exact mem_powersetCard.mpr ⟨s,(mem_triangles.mp (mem_filter.mp m).1).1⟩
  have low : 3 ≤ L.card := (mem_filter.mp hq).2
  have cap : (q.powersetCard 3).card = 4 := by rw [card_powersetCard,sz];rfl
  have only : (q.powersetCard 3 \ L).card ≤ 1 := by
    rw [card_sdiff_of_subset sub]; omega
  let t : Finset Label := {i,j,k}
  have st : t ⊆ q := by simp [t,insert_subset_iff,hi,hj,hk]
  have n : t.card = 3 := card_eq_three.mpr ⟨_,_,_,ij,ik,jk,rfl⟩
  by_cases tl : t ∈ L
  · exact h.corner_imaginary no (mem_filter.mp tl).1 i j k (by simp [t]) (by simp [t])
      (by simp [t]) ij ik jk
  have outside : ¬ q ⊆ t := fun le => by have g := card_le_card le;omega
  obtain ⟨a,ha,nt⟩ := not_subset.mp outside
  have ne {x} (hx : x ∈ t) : a ≠ x := fun e => nt (e.symm ▸ hx)
  have get (b c : Label) (hb : b ∈ t) (hc : c ∈ t) (bc : b ≠ c) :
      (S.triple a b c).re = 0 := by
    have abc : ({a,b,c} : Finset Label) ∈ L := by
      by_contra absent
      have eq : ({a,b,c} : Finset Label) = t := card_le_one.mp only _
        (mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨by
          simp [insert_subset_iff,ha,st hb,st hc],card_eq_three.mpr ⟨_,_,_,ne hb,ne hc,bc,rfl⟩⟩,
          absent⟩) _ (mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨st,n⟩,tl⟩)
      exact nt (eq ▸ (show a ∈ ({a,b,c} : Finset Label) by simp))
    exact h.corner_imaginary no (mem_filter.mp abc).1 a b c (by simp) (by simp) (by simp)
      (ne hb) (ne hc) bc
  have ti : i ∈ t := by simp [t]
  have tj : j ∈ t := by simp [t]
  have tk : k ∈ t := by simp [t]
  exact skew_last S (ne ti) (ne tj) (ne tk)
    (get i j ti tj ij) (get j k tj tk jk) (get k i tk ti ik.symm)

/-- The comparison has a homogeneous five-set. The signs in this
statement are the ratios of triples, not their complex phases. -/
theorem TriangleSigns.homogeneous_five (h : S.TriangleSigns T) :
    ∃ b : Bool, ∃ A : Finset Label, A.card = 5 ∧ Mono (S.faceColor T) b A := by
  by_contra! none
  have no : NoFive (S.faceColor T) := none
  obtain ⟨q,hq,r,hr,ne,t,ht,u,v⟩ := rich_overlap h.face_parity no
  have bound := (h.rich_skew no hq).inter_le_two (h.rich_skew no hr)
    (mem_quartets.mp (mem_filter.mp hq).1).1 (mem_quartets.mp (mem_filter.mp hr).1).1 ne
  have st := (mem_triangles.mp (mem_filter.mp ht).1).1
  have le := card_le_card (subset_inter u v)
  omega

theorem squares_homogeneous_five (S T : SIC) (a : Label)
    (power : ∀ i j, T.triple a i j ^ 2 = S.triple a i j ^ 2) :
    ∃ b : Bool, ∃ A : Finset Label, A.card = 5 ∧ Mono (S.faceColor T) b A :=
  (S.signs_of_marked_squares T a power).homogeneous_five

end Sic4.SIC

import Sic4.SevenSpan
import Sic4.SevenRank
import Sic4.SevenConnect

/-! The seven common labels convert one missing diagonal entry into
vanishing of every mixed cubic row. -/
noncomputable section
namespace Sic4.Seven
open Finset Matrix

def silent (S T : SIC) (J : Finset Label) : Prop :=
  ∀ a b c : Vec, Q S T (mon S J) (lin a * lin b * lin c) = 0

theorem three (S : SIC) (J : Finset Label) (hj : J.card = 3) :
    ∃ a b c : Vec, mon S J = lin a * lin b * lin c := by
  obtain ⟨i,j,k,ij,ik,jk,rfl⟩ := card_eq_three.mp hj
  exact ⟨S.v i,S.v j,S.v k,by simp [mon,ij,ik,jk,mul_assoc]⟩

private theorem reduces (S T : SIC) (J : Finset Label) (sub : J ⊆ S.common T)
    (hj : J.card = 3) (i : Label) (hi : i ∈ J) (a b : Vec) :
    Q S T (mon S J) (lin (S.v i) * (lin a * lin b)) = 0 := by
  obtain ⟨u,v,e⟩ := two S _ (show (J.erase i).card = 2 by rw [card_erase_of_mem hi,hj])
  have split : mon S J = lin (S.v i) * mon S (J.erase i) :=
    (mul_prod_erase J (fun l => lin (S.v l)) hi).symm
  rw [split,extract S T i (sub hi),e,mixed,mul_zero]

/-- Three annihilating directions plus one other direction fill the
entire slot. The two remaining factors are arbitrary. -/
private theorem replace_one (S T : SIC) (fs : S.FullSpark4) (J : Finset Label)
    (sub : J ⊆ S.common T) (hj : J.card = 3) (i : Label) (hi : i ∉ J)
    (a b : Vec) (e : Q S T (mon S J) (lin (S.v i) * (lin a * lin b)) = 0) (z : Vec) :
    Q S T (mon S J) (lin z * (lin a * lin b)) = 0 := by
  refine fill S T fs _ _ (insert i J) (by rw [card_insert_of_notMem hi,hj]) ?_ z
  intro k hk
  rcases mem_insert.mp hk with rfl | h
  · exact e
  · exact reduces S T J sub hj k h a b

theorem silent_of_pair (S T : SIC) (fs : S.FullSpark4) (I J : Finset Label)
    (sub : I ⊆ S.common T) (hi : I.card = 3) (hj : J.card = 3)
    (dis : Disjoint I J) (e : Q S T (mon S I) (mon S J) = 0) : silent S T I := by
  obtain ⟨i,j,k,ij,ik,jk,rfl⟩ := card_eq_three.mp hj
  have n (l : Label) (h : l ∈ ({i,j,k} : Finset Label)) : l ∉ I :=
    fun m => disjoint_left.mp dis m h
  have f := replace_one S T fs I sub hi
  have f1 := f i (n i (by simp)) (S.v j) (S.v k) (by simpa [mon,ij,ik,jk] using e)
  intro a b c
  have f2 := f j (n j (by simp)) a (S.v k) (by rw [mul_left_comm]; exact f1 a)
  have f3 := f k (n k (by simp)) b a
    (by rw [mul_comm (lin (S.v k)),mul_assoc]; exact f2 b)
  rw [mul_comm, mul_comm (lin a)]
  exact f3 c

/-- All rows indexed by common triples vanish. -/
theorem silent_all (S T : SIC) (fs : S.FullSpark4) (h : 7 ≤ (S.common T).card) :
    ∀ A : Finset Label, A ⊆ S.common T → A.card = 3 → silent S T A := by
  apply spread (S.common T) h (silent S T)
  · intro I J _ hj ci cj dis p
    apply silent_of_pair S T fs J I hj cj ci dis.symm
    obtain ⟨a,b,c,eq⟩ := three S J cj
    rw [reverse,eq,p a b c,star_zero]
  · obtain ⟨B,hb,cb⟩ := exists_subset_card_eq (show 6 ≤ (S.common T).card by omega)
    obtain ⟨I,J,ib,_,ci,cj,dis,eq⟩ := zero_column S T h B cb (mon S)
      (fun I J => Q S T (mon S I) (mon S J)) (fun _ _ => rfl)
      (fun I J ti _ => meeting S T I J (ti.trans hb))
    exact ⟨I,ib.trans hb,ci,silent_of_pair S T fs I J (ib.trans hb) ci cj dis eq⟩

end Sic4.Seven

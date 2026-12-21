import Sic4.TightFaceCount

/-! The sign of a triangle of labelled SIC lines descends to an
unordered three-set. The two-graph parity law holds for both colors. -/

noncomputable section
namespace Sic4.SIC
open Finset TwoGraph
open scoped Classical

variable {S T : SIC}

/-- A negative face is recorded as true. Sets of sizes other than
three are given the value false. -/
def faceColor (S T : SIC) : Coloring := fun q =>
  decide (q.card = 3 ∧ ∃ x ∈ q, ∃ y ∈ q, ∃ z ∈ q,
    x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ S.triangleRatio T x y z = -1)

namespace TriangleSigns

theorem face_true (h : S.TriangleSigns T) (x y z : Label)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) :
    S.faceColor T {x,y,z} = true ↔ S.triangleRatio T x y z = -1 := by
  rw [faceColor, decide_eq_true_eq]
  constructor
  · rintro ⟨_,i,hi,j,hj,k,hk,ij,ik,jk,neg⟩
    have r := S.triangleRatio_rotate T x y z
    have s := S.triangleRatio_rotate T y z x
    have u := h.reverse x y z
    have v := h.reverse y z x
    have w := h.reverse z x y
    simp only [mem_insert, mem_singleton] at hi hj hk
    grind
  · intro hn
    exact ⟨card_eq_three.mpr ⟨x,y,z,xy,xz,yz,rfl⟩,
      x,by simp,y,by simp,z,by simp,xy,xz,yz,hn⟩

theorem face_false (h : S.TriangleSigns T) (x y z : Label)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) :
    S.faceColor T {x,y,z} = false ↔ S.triangleRatio T x y z = 1 := by
  rw [← Bool.not_eq_true,h.face_true x y z xy xz yz]
  rcases h.all x y z with p | p <;> norm_num [p]

private theorem incidence (h : S.TriangleSigns T) (x y z : Label)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) :
    (if S.faceColor T {x,y,z} = true then (1 : ℕ) else 0) = S.negativeFace T x y z := by
  simp only [negativeFace,h.face_true x y z xy xz yz]

private theorem four_faces (x y z w : Label)
    (xy : x ≠ y) (xz : x ≠ z) (xw : x ≠ w)
    (yz : y ≠ z) (yw : y ≠ w) (zw : z ≠ w)
    (f : Finset Label → ℕ) :
    (∑ t ∈ ({x,y,z,w} : Finset Label).powersetCard 3, f t) =
      f {x,y,z} + f {x,y,w} + f {x,z,w} + f {y,z,w} := by
  let a : Finset Label := {x,y,z}
  let b : Finset Label := {x,y,w}
  let c : Finset Label := {x,z,w}
  let d : Finset Label := {y,z,w}
  have ab : a ≠ b := fun he => (show z ∉ b by simp [b,xz.symm,yz.symm,zw])
    (he ▸ (show z ∈ a by simp [a]))
  have ac : a ≠ c := fun he => (show y ∉ c by simp [c,xy.symm,yz,yw])
    (he ▸ (show y ∈ a by simp [a]))
  have ad : a ≠ d := fun he => (show x ∉ d by simp [d,xy,xz,xw])
    (he ▸ (show x ∈ a by simp [a]))
  have bc : b ≠ c := fun he => (show y ∉ c by simp [c,xy.symm,yz,yw])
    (he ▸ (show y ∈ b by simp [b]))
  have bd : b ≠ d := fun he => (show x ∉ d by simp [d,xy,xz,xw])
    (he ▸ (show x ∈ b by simp [b]))
  have cd : c ≠ d := fun he => (show x ∉ d by simp [d,xy,xz,xw])
    (he ▸ (show x ∈ c by simp [c]))
  have e : ({a,b,c,d} : Finset (Finset Label)) = ({x,y,z,w} : Finset Label).powersetCard 3 := by
    apply eq_of_subset_of_card_le
    · intro t ht
      simp only [mem_insert,mem_singleton] at ht
      rcases ht with rfl | rfl | rfl | rfl
      · exact mem_powersetCard.mpr ⟨by simp [a],card_eq_three.mpr ⟨_,_,_,xy,xz,yz,rfl⟩⟩
      · exact mem_powersetCard.mpr ⟨by simp [b],card_eq_three.mpr ⟨_,_,_,xy,xw,yw,rfl⟩⟩
      · exact mem_powersetCard.mpr ⟨by simp [c],card_eq_three.mpr ⟨_,_,_,xz,xw,zw,rfl⟩⟩
      · exact mem_powersetCard.mpr ⟨by simp [d],card_eq_three.mpr ⟨_,_,_,yz,yw,zw,rfl⟩⟩
    · rw [card_powersetCard,card_eq_four.mpr ⟨x,y,z,w,xy,xz,xw,yz,yw,zw,rfl⟩,
        card_eq_four.mpr ⟨a,b,c,d,ab,ac,ad,bc,bd,cd,rfl⟩]
      decide
  rw [← e,sum_insert (by simp [ab,ac,ad]),sum_insert (by simp [bc,bd]),
    sum_insert (by simp [cd]),sum_singleton,← add_assoc,← add_assoc]

/-- Every four-set contains zero, two or four triangles of either color. -/
theorem face_parity (h : S.TriangleSigns T) : Parity (S.faceColor T) := by
  intro q hq col
  have pair : (faces (S.faceColor T) true q).card + (faces (S.faceColor T) false q).card = 4 := by
    have n : (q.powersetCard 3).card = 4 := by rw [card_powersetCard,hq]; rfl
    simpa only [faces,Bool.not_eq_true] using
      (filter_card_add_filter_neg_card_eq_card (s := q.powersetCard 3)
        (fun t => S.faceColor T t = true)).trans n
  have even : Even (faces (S.faceColor T) true q).card := by
    obtain ⟨x,y,z,w,xy,xz,xw,yz,yw,zw,rfl⟩ := card_eq_four.mp hq
    have e := four_faces x y z w xy xz xw yz yw zw
      (fun t => if S.faceColor T t = true then 1 else 0)
    rw [sum_boole,Nat.cast_id,h.incidence x y z xy xz yz,
      h.incidence x y w xy xw yw,h.incidence x z w xz xw zw,h.incidence y z w yz yw zw] at e
    unfold faces
    rw [e]
    exact h.twoGraph x y z w
  obtain ⟨m,hm⟩ := even
  cases col <;> omega

end TriangleSigns
end Sic4.SIC

import Sic4.TriangleSign
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

noncomputable section
namespace Sic4.TwoGraph
open Finset
open scoped Classical

/-- The value true denotes a negative triangle. -/
abbrev Coloring := Finset Label → Bool

def faces (F : Coloring) (b : Bool) (A : Finset Label) :=
  (A.powersetCard 3).filter fun t => F t = b

def Mono (F : Coloring) (b : Bool) (A : Finset Label) : Prop :=
  ∀ t ∈ A.powersetCard 3, F t = b

/-- Each four-set has zero, two or four triangles of either color. -/
def Parity (F : Coloring) : Prop :=
  ∀ q : Finset Label, q.card = 4 → ∀ b : Bool, (faces F b q).card = 0 ∨
    (faces F b q).card = 2 ∨ (faces F b q).card = 4

def candidates (F : Coloring) (b : Bool) (t : Finset Label) : Finset Label :=
  (univ \ t).filter fun x => Mono F b (insert x t)

def NoFive (F : Coloring) : Prop :=
  ∀ b : Bool, ∀ A : Finset Label, A.card = 5 → ¬ Mono F b A

variable {F : Coloring} {b : Bool} {t : Finset Label}

theorem face_cap {q : Finset Label} (hq : q.card = 4) :
    (faces F b q).card = 4 ↔ Mono F b q := by
  have n : (q.powersetCard 3).card = 4 := by rw [card_powersetCard,hq]; rfl
  change ((q.powersetCard 3).filter _).card = 4 ↔ _
  rw [← n,card_filter_eq_iff]
  rfl

theorem mem_candidates {x : Label} :
    x ∈ candidates F b t ↔ x ∉ t ∧ Mono F b (insert x t) := by
  simp [candidates]

private theorem triple (x y z : Label) (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) :
    ( {x,y,z} : Finset Label).card = 3 :=
  card_eq_three.mpr ⟨x,y,z,xy,xz,yz,rfl⟩

private theorem close (par : Parity F) (x y i j : Label)
    (xy : x ≠ y) (xi : x ≠ i) (xj : x ≠ j) (yi : y ≠ i) (yj : y ≠ j) (ij : i ≠ j)
    (a : F {x,i,j} = b) (c : F {y,i,j} = b) (d : F {x,y,i} = b) :
    F {x,y,j} = b := by
  let q : Finset Label := {x,y,i,j}
  have hq : q.card = 4 := card_eq_four.mpr ⟨x,y,i,j,xy,xi,xj,yi,yj,ij,rfl⟩
  let r : Finset (Finset Label) := {{x,i,j},{y,i,j},{x,y,i}}
  have h1 : ({x,i,j} : Finset Label) ≠ {y,i,j} := by
    intro e
    have := e ▸ (show x ∈ ({x,i,j} : Finset Label) by simp)
    simp [xy,xi,xj] at this
  have h2 : ({x,i,j} : Finset Label) ≠ {x,y,i} := by
    intro e
    have := e ▸ (show j ∈ ({x,i,j} : Finset Label) by simp)
    simp [xj.symm,yj.symm,ij.symm] at this
  have h3 : ({y,i,j} : Finset Label) ≠ {x,y,i} := by
    intro e
    have := e ▸ (show j ∈ ({y,i,j} : Finset Label) by simp)
    simp [xj.symm,yj.symm,ij.symm] at this
  have hr : r.card = 3 := card_eq_three.mpr ⟨_,_,_,h1,h2,h3,rfl⟩
  have sub : r ⊆ faces F b q := by
    intro u hu
    simp only [r,mem_insert,mem_singleton] at hu
    rcases hu with rfl|rfl|rfl
    · exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨by simp [q], triple x i j xi xj ij⟩,a⟩
    · exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨by simp [q], triple y i j yi yj ij⟩,c⟩
    · exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨by simp [q], triple x y i xy xi yi⟩,d⟩
  have low := card_le_card sub
  have cases := par q hq b
  have k : (faces F b q).card = 4 := by omega
  exact (face_cap hq).mp k _ (mem_powersetCard.mpr ⟨by simp [q],triple x y j xy xj yj⟩)

private theorem add (h : Mono F b t) (x : Label) (_hx : x ∉ t)
    (p : ∀ i ∈ t, ∀ j ∈ t, i ≠ j → F {x,i,j} = b) : Mono F b (insert x t) := by
  intro u hu
  obtain ⟨sub,sz⟩ := mem_powersetCard.mp hu
  by_cases xu : x ∈ u
  · have g := card_erase_of_mem xu
    obtain ⟨i,j,ij,e⟩ := card_eq_two.mp (show (u.erase x).card = 2 by omega)
    have sub' : ({i,j} : Finset Label) ⊆ t := by
      rw [← e]
      intro z hz
      exact (mem_insert.mp (sub (mem_erase.mp hz).2)).resolve_left (mem_erase.mp hz).1
    rw [← insert_erase xu,e]
    exact p _ (sub' (by simp)) _ (sub' (by simp)) ij
  exact h u (mem_powersetCard.mpr ⟨fun z hz =>
    (mem_insert.mp (sub hz)).resolve_left (by rintro rfl; exact xu hz),sz⟩)

theorem mixed (par : Parity F) (no : NoFive F) (ht : t.card = 3)
    {x y i : Label} (hx : x ∈ candidates F b t) (hy : y ∈ candidates F b t)
    (hi : i ∈ t) (xy : x ≠ y) : F {x,y,i} = !b := by
  obtain ⟨xt,ax⟩ := mem_candidates.mp hx
  obtain ⟨yt,ay⟩ := mem_candidates.mp hy
  have xi : x ≠ i := by rintro rfl; contradiction
  have yi : y ≠ i := by rintro rfl; contradiction
  by_contra he
  have e : F {x,y,i} = b := by cases b <;> simpa using he
  have allj (j) (hj : j ∈ t) : F {x,y,j} = b := by
    by_cases ij : i = j
    · exact ij ▸ e
    have xj : x ≠ j := by rintro rfl; contradiction
    have yj : y ≠ j := by rintro rfl; contradiction
    exact close par x y i j xy xi xj yi yj ij
      (ax _ (mem_powersetCard.mpr ⟨by simp [insert_subset_iff,hi,hj],triple x i j xi xj ij⟩))
      (ay _ (mem_powersetCard.mpr ⟨by simp [insert_subset_iff,hi,hj],triple y i j yi yj ij⟩)) e
  have hxt : x ∉ insert y t := by simp [xt,xy]
  apply no b (insert x (insert y t)) (by rw [card_insert_of_notMem hxt,
    card_insert_of_notMem yt,ht])
  apply add ay _ hxt
  intro j hj k hk jk
  rcases mem_insert.mp hj with rfl|jt
  · exact allj k ((mem_insert.mp hk).resolve_left jk.symm)
  rcases mem_insert.mp hk with rfl|kt
  · rw [pair_comm j k]
    exact allj j jt
  exact ax _ (mem_powersetCard.mpr ⟨by simp [insert_subset_iff,jt,kt],
    triple x j k (by rintro rfl; contradiction) (by rintro rfl; contradiction) jk⟩)

theorem other (par : Parity F) (no : NoFive F) (ht : t.card = 3)
    {i : Label} (hi : i ∈ t) (v : Finset Label) (hv : v ⊆ candidates F b t) :
    Mono F (!b) (insert i v) := by
  have ne (x) (hx : x ∈ v) : x ≠ i := by
    rintro rfl
    exact (mem_candidates.mp (hv hx)).1 hi
  have e (x) (hx : x ∈ v) (y) (hy : y ∈ v) (xy : x ≠ y) :
      F {x,y,i} = !b := mixed par no ht (hv hx) (hv hy) hi xy
  have m : Mono F (!b) v := by
    intro u hu
    obtain ⟨sub,sz⟩ := mem_powersetCard.mp hu
    obtain ⟨x,y,z,xy,xz,yz,rfl⟩ := card_eq_three.mp sz
    have vx : x ∈ v := sub (by simp)
    have vy : y ∈ v := sub (by simp)
    have vz : z ∈ v := sub (by simp)
    exact close par x y i z xy (ne _ vx) xz (ne _ vy) yz (ne _ vz).symm
      (by rw [pair_comm i z]; exact e _ vx _ vz xz)
      (by rw [pair_comm i z]; exact e _ vy _ vz yz)
      (e _ vx _ vy xy)
  apply add m _ (fun h => ne _ h rfl)
  intro x hx y hy xy
  rw [insert_comm i x,pair_comm i y]
  exact e _ hx _ hy xy

theorem candidates_cap (par : Parity F) (no : NoFive F) (ht : t.card = 3) (col : Bool) :
    (candidates F col t).card ≤ 3 := by
  by_contra! h
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < t.card by omega)
  obtain ⟨v,hv,sz⟩ := exists_subset_card_eq (show 4 ≤ (candidates F col t).card by omega)
  have out : i ∉ v := fun h' => (mem_candidates.mp (hv h')).1 hi
  exact no (!col) _ (by rw [card_insert_of_notMem out,sz]) (other par no ht hi v hv)

theorem candidates_dual (par : Parity F) (no : NoFive F) (ht : t.card = 3)
    (tight : (candidates F b t).card = 3) :
    F (candidates F b t) = (!b) ∧ candidates F (!b) (candidates F b t) = t := by
  let v := candidates F b t
  have h (x) (hx : x ∈ t) : Mono F (!b) (insert x v) :=
    other par no ht hx _ (Subset.refl v)
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < t.card by omega)
  refine ⟨h i hi _ (mem_powersetCard.mpr ⟨subset_insert _ _,tight⟩),?_⟩
  have sub : t ⊆ candidates F (!b) v := fun x hx =>
    mem_candidates.mpr ⟨fun a => (mem_candidates.mp a).1 hx,h x hx⟩
  exact (eq_of_subset_of_card_le sub (by rw [ht]; exact candidates_cap par no tight (!b))).symm

end Sic4.TwoGraph

import Sic4.SixCompare
import Sic4.SevenCommon
import Sic4.AntiClassification

/-! A certificate for six prescribed rays, and the obstruction it
poses to matching a conjugate configuration. -/
noncomputable section
namespace Sic4.Six
open Matrix Finset
open scoped Matrix

def slots : Finset I := (univ.erase r).erase s

theorem mem_slots (u : I) : u ∈ slots ↔ u ≠ r ∧ u ≠ s := by
  simp [slots,and_comm]

def anchors (t : I → Label) : Finset Label := slots.image t

theorem outside (t : I → Label) (i : Label) : i ∉ anchors t ↔ away t i := by
  simp only [anchors,mem_image,mem_slots,not_exists,not_and,away]
  constructor
  · intro h j jr js eq
    exact h j ⟨jr,js⟩ eq.symm
  · intro h j hjs eq
    exact h j hjs.1 hjs.2 eq.symm

private theorem repeats (A : Forms) (x : Vec) {a b : I} (na : a ∈ slots)
    (nb : b ∈ slots) (ab : a ≠ b) (same : A a = A b) : jac A x = 0 := by
  obtain ⟨ar,as'⟩ := (mem_slots a).mp na
  obtain ⟨br,bs⟩ := (mem_slots b).mp nb
  let D := ((block A x x).updateRow r (left (star x))).updateRow s (right x)
  have he : D a = D b := by
    unfold D
    rw [updateRow_ne as',updateRow_ne ar,updateRow_ne bs,updateRow_ne br]
    funext l
    simp only [block,Matrix.of_apply,same]
  exact Matrix.det_zero_of_row_eq ab he

theorem active_injective (S : SIC) (t : I → Label) (k : Label)
    (h : jac (measure S t) (S.v k) ≠ 0) : Set.InjOn t (↑slots : Set I) := by
    intro a ha b hb eq
    by_contra ab
    exact h (repeats _ _ ha hb ab (by simp only [measure,eq]))

theorem six_labels (S : SIC) (t : I → Label) (k : Label)
    (h : jac (measure S t) (S.v k) ≠ 0) : (anchors t).card = 6 := by
  rw [anchors,card_image_of_injOn (active_injective S t k h)]
  decide

def determines (S : SIC) (B : Finset Label) : Prop :=
  ∀ T : SIC, B ⊆ S.common T → ∃ σ : Equiv.Perm Label, ∀ i, S.P i = T.P (σ i)

/-- The two non-anchor values need only differ. No nondegeneracy or
finiteness assumption on the intersection of the six quadrics is used. -/
theorem six_test (S : SIC) (fs : S.FullSpark4) (t : I → Label)
    (i j : Label) (hi : away t i) (hj : away t j)
    (ne : jac (measure S t) (S.v i) ≠ jac (measure S t) (S.v j)) :
    (anchors t).card = 6 ∧ determines S (anchors t) := by
  obtain ⟨k,hk,nz⟩ : ∃ k, away t k ∧ jac (measure S t) (S.v k) ≠ 0 := by
    by_cases v : jac (measure S t) (S.v i) = 0
    · exact ⟨j,hj,fun e => ne (v.trans e.symm)⟩
    · exact ⟨i,hi,v⟩
  have card := six_labels S t k nz
  refine ⟨card,fun T st => ?_⟩
  have sh : shared S T t := fun u ur us =>
    st (mem_image_of_mem t ((mem_slots u).mpr ⟨ur,us⟩))
  have more := force_common S T t sh i j hi hj ne k nz
  apply Seven.seven_common S T fs
  have n := card_le_card (insert_subset more st)
  rw [card_insert_of_notMem ((outside t k).mpr hk), card] at n
  exact n

/-- Some unitary copy of the conjugate contains these same rays. -/
def mirror (S : SIC) (B : Finset Label) : Prop :=
  ∃ (T : SIC) (σ : Equiv.Perm Label), S.conjugateFrame.EquivalentVia T σ ∧ B ⊆ S.common T

theorem standard_of_mirror (S : SIC) (B : Finset Label)
    (h : determines S B) (m : mirror S B) : S.IsStandard := by
  obtain ⟨T,σ,q,e⟩ := m
  obtain ⟨τ,l⟩ := h T e
  have k : S.EquivalentVia T τ := by
    apply (S.equivalentVia_iff_triple T τ 0).mpr
    intro i j
    rw [S.triple_trace, T.triple_trace,l,l,l]
  obtain ⟨U,hu,hv⟩ := q.trans k.symm
  exact S.standard_iff_anti.mpr ⟨U,_,hu,hv⟩

theorem mirror_of_standard (S : SIC) (h : S.IsStandard) (B : Finset Label) :
    mirror S B := by
  obtain ⟨U,σ,hu,hv⟩ := S.standard_iff_anti.mp h
  exact ⟨S,σ,⟨U,hu,hv⟩,fun i _ => (S.mem_common S i).mpr ⟨i,rfl⟩⟩

end Sic4.Six

import Sic4.TernaryLetters
import Mathlib.Data.Fintype.CardEmbedding

/-! Ordered copies of a marked subset, with one entry per interior letter. -/
noncomputable section
namespace Sic4.Flow
open Finset Sic4.SIC
open scoped Classical

def cut (B : Finset Label) (τ : Equiv.Perm Label) : ↥B ↪ Label :=
  ⟨fun i => τ i.val, fun _ _ e => Subtype.ext (τ.injective e)⟩

abbrev Copies (B : Finset Label) := ↥(Set.range (cut B))

def lift {B : Finset Label} (x : Copies B) : Equiv.Perm Label :=
  Classical.choose x.property

def keep (B : Finset Label) (a : Label) (e : Letter) : Prop :=
  e.1 ∈ B.erase a ∧ e.2 ∈ B.erase a ∧ e.1 ≠ e.2

def width (B : Finset Label) (a : Label) (e : Letter) : ℕ :=
  if keep B a e then 560 else 0

def table (S : SIC) (B : Finset Label) (a : Label) (x : Bool × Copies B) :
    Matrix Label Label ℂ :=
  Matrix.of fun i j => if keep B a (i,j) then
    (copyChart S a (x.1,lift x.2)).val i j else 1

def sign (B : Finset Label) (x : Bool × Copies B) : ℂ := if x.1 then -1 else 1

def difference (S : SIC) (B : Finset Label) (a : Label) (w : List Letter) : ℂ :=
  ∑ x : Bool × Copies B, sign B x * wordVal (table S B a x) w

theorem label_lift (B : Finset Label) (τ : Equiv.Perm Label) (i : Label) (hi : i ∈ B) :
    lift (B := B) ⟨cut B τ,τ,rfl⟩ i = τ i := by
  let x : Copies B := ⟨cut B τ,τ,rfl⟩
  have e : cut B (lift x) = cut B τ := Classical.choose_spec x.property
  exact congrArg (fun f : ↥B ↪ Label => f ⟨i,hi⟩) e

theorem copy_count (B : Finset Label) (size : B.card = 6) :
    Fintype.card (Bool × Copies B) ≤ 11531520 := by
  rw [Fintype.card_prod, Fintype.card_bool]
  have sub : Fintype.card (Copies B) ≤ Fintype.card (↥B ↪ Label) :=
    Fintype.card_le_of_injective Subtype.val Subtype.val_injective
  refine (Nat.mul_le_mul_left 2 sub).trans ?_
  rw [Fintype.card_embedding_eq, Fintype.card_coe,size,Fintype.card_fin]
  decide

theorem table_count (S : SIC) (B : Finset Label) (a : Label) (e : Letter) :
    (Set.range (fun x => table S B a x e.1 e.2)).ncard ≤ 2 * width B a e + 1 := by
  unfold table width
  simp only [Matrix.of_apply]
  by_cases h : keep B a e
  · simp only [if_pos h]
    refine (Set.ncard_le_ncard (t := Set.range (fun p : Orientation =>
      (copyChart S a p).val e.1 e.2)) ?_).trans ((scalar_width S a e).trans ?_)
    · rintro _ ⟨x,rfl⟩
      exact ⟨(x.1,lift x.2),rfl⟩
    · unfold halfBound
      split <;> decide
  · simp only [if_neg h]
    exact (Set.ncard_le_ncard (t := ({1} : Set ℂ)) (by
      rintro _ ⟨x,rfl⟩; rfl)).trans (by simp)

theorem table_pair (S : SIC) (B : Finset Label) (a : Label) (e : Letter) :
    ∃ d : ℂ, d ≠ 0 ∧ ∀ x, table S B a x e.1 e.2 * table S B a x e.2 e.1 = d := by
  have swap : keep B a (e.2,e.1) ↔ keep B a e :=
    ⟨fun h => ⟨h.2.1,h.1,Ne.symm h.2.2⟩,fun h => ⟨h.2.1,h.1,Ne.symm h.2.2⟩⟩
  by_cases h : keep B a e
  · refine ⟨1/5, by norm_num, fun x => ?_⟩
    simp only [table,Matrix.of_apply,if_pos h,if_pos (swap.mpr h)]
    exact (copyChart S a (x.1,lift x.2)).property.2.2.1 _ _ h.2.2
  · exact ⟨1,one_ne_zero,fun x => by
      simp only [table,Matrix.of_apply,if_neg h,if_neg (mt swap.mp h),one_mul]⟩

end Sic4.Flow

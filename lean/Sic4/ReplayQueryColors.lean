import Sic4.ReplayQueryCheck
import Sic4.ReplayQueryCache

/-! # The two color classes

A palette entry acts bijectively on the three anchors and, separately,
on all auxiliary slots. It need not preserve which original filling
supplied a slot. The two sets of slots are disjoint before this action.
-/
namespace Sic4.Anchor.Replay.Queries
open Graph

set_option Elab.async false
set_option maxHeartbeats 48000000
set_option maxRecDepth 8192

private def legal (n p : ℕ) : Prop :=
  (∀ i : Fin 3, (image p i.val).val < 3) ∧
  (∀ i j : Fin 3, image p i.val = image p j.val → i = j) ∧
  (∀ i : Fin n, 3 ≤ (image p (3+i.val)).val ∧ (image p (3+i.val)).val < 3+n) ∧
  (∀ i j : Fin n, image p (3+i.val) = image p (3+j.val) → i = j)

private instance (n p : ℕ) : Decidable (legal n p) := by
  unfold legal
  infer_instance

private theorem colors_finite :
    ∀ n : Fin 5, ∀ k : Fin (choices n.val), legal n.val (select n.val k.val) := by
  decide +kernel

private theorem palette_legal (n k : ℕ) (h : 3+n ≤ 7) : legal n (select n k) := by
  have pos : ∀ a : Fin 5, 0 < choices a.val := by decide +kernel
  have hp : 0 < choices n := pos ⟨n,by omega⟩
  have g : legal n (select n (k % choices n)) :=
    colors_finite ⟨n,by omega⟩ ⟨k % choices n,Nat.mod_lt _ hp⟩
  simpa only [select,Nat.mod_mod] using g

private theorem permutations (n k : ℕ) (h : 3+n ≤ 7) :
    ∃ (f : Equiv.Perm (Fin 3)) (g : Equiv.Perm (Fin n)),
    (∀ i, label (n := n) (.inl (f i)) = image (select n k) i.val) ∧
    (∀ i, label (.inr (g i)) = image (select n k) (3+i.val)) := by
  let p := select n k
  obtain ⟨l₁,l₂,r₁,r₂⟩ := palette_legal n k h
  let A (i : Fin 3) : Fin 3 := ⟨(image p i.val).val,l₁ i⟩
  let B (i : Fin n) : Fin n :=
    ⟨(image p (3+i.val)).val - 3, by have := r₁ i; unfold p; omega⟩
  have la (i : Fin 3) : label (n := n) (.inl (A i)) = image p i.val := rfl
  have lb (i : Fin n) : label (.inr (B i)) = image p (3+i.val) := by
    refine Fin.ext ?_
    have hb : (label (.inr (B i))).val = 3+(B i).val := Nat.mod_eq_of_lt (by omega)
    rw [hb]
    exact Nat.add_sub_of_le (r₁ i).1
  have ia : Function.Injective A := by
    intro i j e
    apply l₂
    exact (la i).symm.trans ((congrArg (fun v => label (n := n) (.inl v)) e).trans (la j))
  have ib : Function.Injective B := by
    intro i j e
    apply r₂
    exact (lb i).symm.trans ((congrArg (fun v => label (.inr v)) e).trans (lb j))
  exact ⟨Equiv.ofBijective A (Finite.injective_iff_bijective.mp ia),
    Equiv.ofBijective B (Finite.injective_iff_bijective.mp ib),la,lb⟩

def pos : (u : Filling) → Aux u → Fin (width u)
  | .empty, a => Empty.elim a
  | .single _, _ => (0 : Fin 1)
  | .pair _ _ _, b => if (show Bool from b) = true then (1 : Fin 2) else (0 : Fin 2)

private theorem pos_bij (u : Filling) : Function.Bijective (pos u) := by
  cases u with
  | empty =>
    refine ⟨fun i => Empty.elim i,fun j => Fin.elim0 j⟩
  | single s =>
    change Function.Bijective (fun _ : Unit => (0 : Fin 1))
    exact ⟨fun _ _ _ => Subsingleton.elim _ _,fun _ => ⟨(),Subsingleton.elim _ _⟩⟩
  | pair s t m =>
    change Function.Bijective (fun b : Bool => if b then (1 : Fin 2) else (0 : Fin 2))
    constructor
    · intro i j
      cases i <;> cases j <;> decide
    intro j
    fin_cases j
    · exact ⟨false,rfl⟩
    · exact ⟨true,rfl⟩

def assignSlot (u v : Filling) (p : ℕ) :
    (Fin 3 ⊕ (Aux u ⊕ Aux v)) → Fin 7
  | .inl i => image p i.val
  | .inr (.inl i) => image p (3+(pos u i).val)
  | .inr (.inr i) => image p (3+width u+(pos v i).val)

theorem assignment (u v : Filling) (n k : ℕ) (h : 3+n ≤ 7) (e : width u + width v = n) :
    ∃ (f : Equiv.Perm (Fin 3)) (g : Aux u ⊕ Aux v ≃ Fin n),
      assignSlot u v (select n k) = label ∘ Sum.map f g := by
  subst n
  obtain ⟨f,g,a,b⟩ := permutations _ k h
  let order : Aux u ⊕ Aux v ≃ Fin (width u + width v) :=
    (Equiv.sumCongr (Equiv.ofBijective _ (pos_bij u))
      (Equiv.ofBijective _ (pos_bij v))).trans finSumFinEquiv
  refine ⟨f,order.trans g,?_⟩
  funext x
  rcases x with i | i | i
  · exact (a i).symm
  · exact (b (order (.inl i))).symm
  · rw [assignSlot, Nat.add_assoc]
    exact (b (order (.inr i))).symm

end Sic4.Anchor.Replay.Queries

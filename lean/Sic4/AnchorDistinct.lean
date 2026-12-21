import Sic4.AnchorGraph
import Sic4.AnchorOrbit

/-! Inclusion-exclusion for three distinct distinguished vertices. All
other labels remain unrestricted, including when vertices merge. -/
noncomputable section
namespace Sic4.Anchor.Graph

open Finset
open scoped Classical

set_option maxHeartbeats 1500000
set_option maxRecDepth 3500

variable {U : Type} {n : ℕ}

def assign (p : Triple) (l : U → Label) : Fin 3 ⊕ U → Label :=
  Sum.elim ![p.a,p.b,p.c] l

def homDistinct [Fintype U] (S : SIC) (E : Arcs (Fin 3 ⊕ U)) : ℂ :=
  ∑ x : Samples, ∑ l : U → Label, term S (assign (sample x) l) E

def deltaDistinct [Fintype U] (S : SIC) (E : Arcs (Fin 3 ⊕ U)) : ℝ :=
  (5 : ℝ)^(E.length/2) * (homDistinct S E - homDistinct standard E).re

def mergeAnchors (f : Fin 3 → Fin n) (E : Arcs (Fin 3 ⊕ U)) : Arcs (Fin n ⊕ U) :=
  E.map (Prod.map (Sum.map f id) (Sum.map f id))

def collapse01 : Fin 3 → Fin 2 := ![0,0,1]
def collapse02 : Fin 3 → Fin 2 := ![0,1,0]
def collapse12 : Fin 3 → Fin 2 := ![0,1,1]
def collapseAll : Fin 3 → Fin 1 := ![0,0,0]

@[simp] theorem length_mergeAnchors (f : Fin 3 → Fin n) (E : Arcs (Fin 3 ⊕ U)) :
    (mergeAnchors f E).length = E.length := List.length_map _

private def distinct (a : Fin 3 → Label) : Prop :=
  a 0 ≠ a 1 ∧ a 0 ≠ a 2 ∧ a 1 ≠ a 2

private def entries (x : Samples) : Fin 3 → Label :=
  ![(sample x).a,(sample x).b,(sample x).c]

private theorem sum_distinct (f : (Fin 3 → Label) → ℂ) :
    (∑ x : Samples, f (entries x)) =
      ∑ a : Fin 3 → Label, if distinct a then f a else 0 := by
  rw [← sum_filter]
  refine sum_bij (fun x _ => entries x) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro x _
    exact mem_filter.mpr ⟨mem_univ _,(sample x).ab,(sample x).ac,(sample x).bc⟩
  · intro x _ y _ h
    exact sample_bijective.1 (Triple.ext (congrFun h 0) (congrFun h 1) (congrFun h 2))
  · intro a ha
    obtain ⟨ab,ac,bc⟩ := (mem_filter.mp ha).2
    obtain ⟨x,hx⟩ := sample_bijective.2 ⟨a 0,a 1,a 2,ab,ac,bc⟩
    refine ⟨x,mem_univ _,?_⟩
    change entries x = a
    unfold entries
    rw [hx]
    funext j
    fin_cases j <;> rfl

private theorem sum_merge (f : (Fin 3 → Label) → ℂ)
    (m : Fin 3 → Fin n) (s : Fin n → Fin 3)
    (pred : (Fin 3 → Label) → Prop) [DecidablePred pred]
    (hs : ∀ i, m (s i) = i) (hp : ∀ b : Fin n → Label, pred (b ∘ m))
    (hr : ∀ a : Fin 3 → Label, pred a → (a ∘ s) ∘ m = a) :
    (∑ b : Fin n → Label, f (b ∘ m)) = ∑ a, if pred a then f a else 0 := by
  rw [← sum_filter]
  refine sum_bij (fun b _ => b ∘ m) ?_ ?_ ?_ (fun _ _ => rfl)
  · exact fun b _ => mem_filter.mpr ⟨mem_univ _,hp b⟩
  · intro b _ c _ e
    funext i
    simpa only [Function.comp_apply,hs] using congrFun e (s i)
  · exact fun a ha => ⟨a ∘ s,mem_univ _,hr a (mem_filter.mp ha).2⟩

private theorem exclude (f : (Fin 3 → Label) → ℂ) :
    (∑ x : Samples, f (entries x)) = (∑ a, f a) -
      (∑ b, f (b ∘ collapse01)) - (∑ b, f (b ∘ collapse02)) -
      (∑ b, f (b ∘ collapse12)) + 2 * ∑ b, f (b ∘ collapseAll) := by
  have p := sum_merge f collapse01 ![0,2] (fun a => a 0 = a 1)
    (by decide) (fun _ => rfl) (by
      intro a h
      funext i
      fin_cases i
      · rfl
      · exact h
      · rfl)
  have q := sum_merge f collapse02 ![0,1] (fun a => a 0 = a 2)
    (by decide) (fun _ => rfl) (by
      intro a h
      funext i
      fin_cases i
      · rfl
      · rfl
      · exact h)
  have r := sum_merge f collapse12 ![0,1] (fun a => a 1 = a 2)
    (by decide) (fun _ => rfl) (by
      intro a h
      funext i
      fin_cases i
      · rfl
      · rfl
      · exact h)
  have t := sum_merge f collapseAll ![0] (fun a => a 0 = a 1 ∧ a 0 = a 2)
    (by decide) (fun _ => ⟨rfl,rfl⟩) (by
      intro a h
      funext i
      fin_cases i
      · rfl
      · exact h.1
      · exact h.2)
  rw [sum_distinct,p,q,r,t,mul_sum,← sum_sub_distrib,← sum_sub_distrib,← sum_sub_distrib,
    ← sum_add_distrib]
  refine sum_congr rfl fun a _ => ?_
  by_cases u : a 0 = a 1
  · simp [distinct,u]
    split <;> ring
  by_cases v : a 0 = a 2
  · have w : a 1 ≠ a 2 := fun e => u (v.trans e.symm)
    simp [distinct,v,w,w.symm]
  by_cases w : a 1 = a 2 <;> simp [distinct,u,v,w]

variable [Fintype U] (S : SIC)

theorem hom_sum (E : Arcs (Fin n ⊕ U)) :
    hom S E = ∑ a : Fin n → Label, ∑ l : U → Label, term S (Sum.elim a l) E := by
  rw [hom,← Fintype.sum_prod_type
    (fun p : (Fin n → Label) × (U → Label) => term S (Sum.elim p.1 p.2) E)]
  trans ∑ l : (Fin n ⊕ U → Label), term S l E
  · congr 2
    exact Subsingleton.elim _ _
  let e := Equiv.sumArrowEquivProdArrow (Fin n) U Label
  refine Fintype.sum_equiv e (fun l => term S l E) (fun p => term S (Sum.elim p.1 p.2) E) fun l => ?_
  have h : Sum.elim (e l).1 (e l).2 = l := by
    funext v
    cases v <;> rfl
  exact congrArg (fun x => term S x E) h.symm

theorem hom_mergeAnchors (m : Fin 3 → Fin n) (E : Arcs (Fin 3 ⊕ U)) :
    hom S (mergeAnchors m E) =
      ∑ a : Fin n → Label, ∑ l : U → Label, term S (Sum.elim (a ∘ m) l) E := by
  rw [hom_sum]
  refine sum_congr rfl fun a _ => sum_congr rfl fun l _ => ?_
  rw [mergeAnchors,term_map]
  have h : Sum.elim a l ∘ Sum.map m id = Sum.elim (a ∘ m) l := by
    funext v
    cases v <;> rfl
  rw [h]

theorem homDistinct_eq (E : Arcs (Fin 3 ⊕ U)) :
    homDistinct S E = hom S E -
      hom S (mergeAnchors collapse01 E) - hom S (mergeAnchors collapse02 E) -
      hom S (mergeAnchors collapse12 E) + 2 * hom S (mergeAnchors collapseAll E) := by
  rw [hom_sum,hom_mergeAnchors,hom_mergeAnchors,hom_mergeAnchors,hom_mergeAnchors]
  exact exclude (fun a => ∑ l : U → Label, term S (Sum.elim a l) E)

theorem deltaDistinct_eq (E : Arcs (Fin 3 ⊕ U)) :
    deltaDistinct S E = delta S E -
      delta S (mergeAnchors collapse01 E) - delta S (mergeAnchors collapse02 E) -
      delta S (mergeAnchors collapse12 E) + 2 * delta S (mergeAnchors collapseAll E) := by
  simp only [deltaDistinct,delta,homDistinct_eq,length_mergeAnchors,Complex.sub_re,
    Complex.add_re,two_mul]
  ring

theorem scaled_distinct (E : Arcs (Fin 3 ⊕ U)) :
    (Real.sqrt 5)^E.length * (homDistinct S E - homDistinct standard E).re =
      (Real.sqrt 5)^(E.length % 2) * deltaDistinct S E := by
  have h : (Real.sqrt 5)^E.length = (Real.sqrt 5)^(E.length%2) * 5^(E.length/2) := by
    calc
      _ = (Real.sqrt 5)^(E.length%2 + 2*(E.length/2)) := by rw [Nat.mod_add_div]
      _ = _ := by
        rw [pow_add,pow_mul,Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
  rw [h,deltaDistinct,mul_assoc]

end Sic4.Anchor.Graph

import Sic4.AnchorProduct
import Sic4.AnchorDistinct

/-! A row with one or two independently summed vertices is an ordinary
graph product in the gauge of its first anchor. -/
namespace Sic4.Anchor.Graph
open Finset Link
open scoped Classical

set_option maxHeartbeats 1500000
set_option maxRecDepth 3500

def Aux : Filling → Type
  | .empty => Empty
  | .single _ => Unit
  | .pair _ _ _ => Bool

instance auxFintype (u : Filling) : Fintype (Aux u) := by
  cases u <;> simp only [Aux] <;> infer_instance

instance auxEq (u : Filling) : DecidableEq (Aux u) := by
  cases u <;> simp only [Aux] <;> infer_instance

variable {U W : Type}

def starArcs (i : U) (s : Spoke) : Arcs (Fin 3 ⊕ U) :=
  bundle (.inl 0) (.inr i) s.x ++ bundle (.inl 1) (.inr i) s.y ++
    bundle (.inl 2) (.inr i) s.z

def body : (u : Filling) → Arcs (Fin 3 ⊕ Aux u)
  | .empty => []
  | .single s => starArcs () s
  | .pair s t n => starArcs false s ++ starArcs true t ++
      List.replicate n (.inr false,.inr true)

variable (S : SIC) (p : Triple)

theorem starArcs_val (l : U → Label) (i : U) (s : Spoke) :
    mono S p.a (assign p l) (starArcs i s) = s.val S p (l i) := by
  rw [starArcs,mono_append,mono_append,mono_bundle,mono_bundle,mono_bundle]
  rfl

theorem body_val (u : Filling) :
    (∑ l : Aux u → Label, mono S p.a (assign p l) (body u)) = u.val S p := by
  cases u with
  | empty =>
    change (∑ l : Empty → Label, mono S p.a (assign p l) []) = (1:ℂ)
    simp [mono]
  | single s =>
    refine Fintype.sum_equiv (Equiv.funUnique Unit Label) _ _ fun l => ?_
    exact starArcs_val S p l () s
  | pair s t n =>
    rw [Filling.val, ← Fintype.sum_prod_type
      (fun z : Label × Label => s.val S p z.1 * t.val S p z.2 * bond S p.a z.1 z.2 ^ n)]
    refine Fintype.sum_equiv (Equiv.boolArrowEquivProd Label) _ _ fun l => ?_
    rw [body,mono_append,mono_append,starArcs_val,starArcs_val]
    simp only [mono,List.map_replicate,List.prod_replicate]
    rfl

def inset (f : U → W) (E : Arcs (Fin 3 ⊕ U)) : Arcs (Fin 3 ⊕ W) :=
  E.map (Prod.map (Sum.map id f) (Sum.map id f))

theorem inset_val (l : W → Label) (f : U → W) (E : Arcs (Fin 3 ⊕ U)) :
    mono S p.a (assign p l) (inset f E) =
      mono S p.a (assign p (l ∘ f)) E := by
  rw [inset, mono_map]
  have h : assign p l ∘ Sum.map id f = assign p (l ∘ f) := by
    funext j
    cases j <;> rfl
  rw [h]

def both (u v : Filling) : Arcs (Fin 3 ⊕ (Aux u ⊕ Aux v)) :=
  inset Sum.inl (body u) ++ (inset Sum.inr (body v)).map Prod.swap

theorem both_val (u v : Filling) :
    (∑ l : Aux u ⊕ Aux v → Label, mono S p.a (assign p l) (both u v)) =
      u.val S p * star (v.val S p) := by
  rw [← body_val, ← body_val, star_sum, sum_mul]
  simp only [mul_sum]
  rw [← Fintype.sum_prod_type
    (fun z : (Aux u → Label) × (Aux v → Label) =>
      mono S p.a (assign p z.1) (body u) * star (mono S p.a (assign p z.2) (body v)))]
  refine Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow (Aux u) (Aux v) Label)
    _ _ fun l => ?_
  rw [both,mono_append,mono_reverse,inset_val,inset_val]
  rfl

end Sic4.Anchor.Graph

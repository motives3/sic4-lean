import Sic4.ReplayQueryColors
import Sic4.ReplayQueryTransport

/-! # Exact incidence accounting for the Gram query

In a bundle with negative signed multiplicity every arc changes
direction. A subsequent global reversal acts on all bundles, including
the rim. We do not cancel any arc incident to a free vertex.
-/
namespace Sic4.Anchor.Replay.Queries
open Graph

set_option Elab.async false
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192

variable {V U : Type}

private def weigh (f : V → Fin 7) (r : Bool) (E : Arcs V) :=
  (E.map (fun x => tick r (f x.1) (f x.2))).sum

private theorem marked_oriented (f : V → Fin 7) (r : Bool) (E : Arcs V) :
    marked f (oriented r E) = weigh f r E := by
  cases r <;> simp only [marked, oriented, Slots.code, weigh, List.map_map,
    Function.comp_def, Prod.map, tick, Bool.false_eq_true, if_false, if_true,
    Prod.fst_swap, Prod.snd_swap]

private theorem weigh_append (f : V → Fin 7) (r : Bool) (E F : Arcs V) :
    weigh f r (E ++ F) = weigh f r E + weigh f r F := by
  simp [weigh]

private theorem weigh_reverse (f : V → Fin 7) (r : Bool) (E : Arcs V) :
    weigh f r (E.map Prod.swap) = weigh f (!r) E := by
  cases r <;> simp only [weigh, List.map_map, Function.comp_def, Prod.fst_swap,
    Prod.snd_swap, tick, Bool.not_true, Bool.not_false, Bool.false_eq_true, if_true, if_false]

private theorem weigh_inset (f : Fin 3 ⊕ V → Fin 7) (g : U → V) (r : Bool)
    (E : Arcs (Fin 3 ⊕ U)) :
    weigh f r (inset g E) = weigh (f ∘ Sum.map id g) r E := by
  rw [weigh,inset,List.map_map]
  rfl

private theorem weigh_bundle (f : V → Fin 7) (r : Bool) (x y : V) (m : ℤ) :
    weigh f r (bundle x y m) = signed r (f x) (f y) m := by
  by_cases z : m = 0
  · simp [z, weigh, bundle, signed]
  by_cases h : 0 ≤ m <;> simp [weigh, bundle, signed, z, h, List.sum_replicate]

private def onFill (u : Filling) (p t : ℕ) : Fin 3 ⊕ Aux u → Fin 7
  | .inl i => image p i.val
  | .inr i => image p (t+(pos u i).val)

private theorem weigh_star (u : Filling) (p t : ℕ) (r : Bool) (i : Aux u) (s : Spoke) :
    weigh (onFill u p t) r (starArcs i s) = spokeCost p r (t+(pos u i).val) s := by
  simp only [starArcs,weigh_append,weigh_bundle]
  rfl

private theorem weigh_body (u : Filling) (p t : ℕ) (r : Bool) :
    weigh (onFill u p t) r (body u) = bodyCost p r t u := by
  cases u with
  | empty => rfl
  | single s =>
    rw [body, weigh_star]
    rfl
  | pair s w k =>
    rw [body,weigh_append,weigh_append,weigh_star,weigh_star,weigh,List.map_replicate,
      List.sum_replicate,smul_eq_mul]
    rfl

theorem cost_ok (p : ℕ) (r : Bool) (d e : Diagram) :
    marked (assignSlot d.fill e.fill p) (oriented r (glued d e)) = cost p r d e := by
  have l : assignSlot d.fill e.fill p ∘ Sum.map id Sum.inl = onFill d.fill p 3 := by
    funext x
    cases x <;> rfl
  have h : assignSlot d.fill e.fill p ∘ Sum.map id Sum.inr =
      onFill e.fill p (3+width d.fill) := by
    funext x
    cases x <;> rfl
  rw [marked_oriented,glued,weigh_append,both,weigh_append,weigh_reverse,weigh_inset,
    weigh_inset,l,h,weigh_body,weigh_body]
  simp only [rim,weigh_append,weigh_bundle]
  rfl

end Sic4.Anchor.Replay.Queries

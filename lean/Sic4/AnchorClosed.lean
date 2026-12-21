import Sic4.AnchorGlue

/-! A balance check on each individual row suffices for all row pairs. -/
namespace Sic4.Anchor.Graph

set_option maxHeartbeats 1500000
set_option maxRecDepth 3500

variable {V W : Type}

def test (f : V → ℤ) (E : Arcs V) : ℤ :=
  (E.map (fun e => f e.1 - f e.2)).sum

theorem test_eq (f : V → ℤ) (E : Arcs V) :
    test f E = ((E.map Prod.fst).map f).sum - ((E.map Prod.snd).map f).sum := by
  induction E with
  | nil => simp [test]
  | cons e l ih =>
    change f e.1 - f e.2 + test f l = (f e.1 + ((l.map Prod.fst).map f).sum) - (f e.2 + ((l.map Prod.snd).map f).sum)
    rw [ih]
    ring

private theorem count_sum [DecidableEq V] (v : V) (l : List V) :
    (l.map (fun i => if i = v then (1:ℤ) else 0)).sum = (l.count v : ℤ) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    by_cases h : a = v
    · simp [h,ih,add_comm]
    · simp [ih,h]

theorem test_iff (E : Arcs V) :
    Balanced E ↔ ∀ f : V → ℤ, test f E = 0 := by
  classical
  constructor
  · intro h f
    rw [test_eq, (List.Perm.map f h).sum_eq, sub_self]
  intro h
  apply List.perm_iff_count.mpr
  intro i
  have e := h (fun j => if j = i then 1 else 0)
  rw [test_eq,count_sum,count_sum,sub_eq_zero] at e
  exact_mod_cast e

theorem test_bundle (f : V → ℤ) (i j : V) (m : ℤ) :
    test f (bundle i j m) = m * (f i - f j) := by
  unfold bundle
  split
  · rename_i h
    simp [test, List.sum_replicate, abs_of_nonneg h]
  · rename_i h
    simp [test, List.sum_replicate, abs_of_neg (not_le.mp h)]
    ring

theorem test_rim (f : Fin 3 ⊕ V → ℤ) (x y z : ℤ) :
    test f (rim _ x y z) =
    x * (f (.inl 0) - f (.inl 1)) + y * (f (.inl 0) - f (.inl 2)) +
    z * (f (.inl 1) - f (.inl 2)) := by
  simp only [rim,test,List.map_append,List.sum_append]
  exact congrArg₂ (· + ·) (congrArg₂ (· + ·) (test_bundle _ _ _ _)
    (test_bundle _ _ _ _)) (test_bundle _ _ _ _)

theorem test_inset (f : Fin 3 ⊕ W → ℤ) (g : V → W) (E : Arcs (Fin 3 ⊕ V)) :
    test f (inset g E) = test (f ∘ Sum.map id g) E := by
  rw [inset,test,List.map_map]
  rfl

theorem test_reverse (f : V → ℤ) (E : Arcs V) : test f (E.map Prod.swap) = -test f E := by
  rw [test_eq,test_eq]
  simp only [List.map_map,Function.comp_def,Prod.fst_swap,Prod.snd_swap,neg_sub]

theorem test_append (f : V → ℤ) (E F : Arcs V) : test f (E ++ F) = test f E + test f F := by
  simp [test]

def valid (d : Diagram) : Prop :=
  Balanced (body d.fill ++ rim _ (towardB d) (towardC d) d.power)

instance (d : Diagram) : Decidable (valid d) := by unfold valid; infer_instance

theorem glued_balanced {d e : Diagram} (hd : valid d) (he : valid e) :
    Balanced (glued d e) := by
  rw [test_iff]
  intro f
  have u := (test_iff _).mp hd (f ∘ Sum.map id Sum.inl)
  have v := (test_iff _).mp he (f ∘ Sum.map id Sum.inr)
  simp only [glued,both,test_append,test_reverse,test_inset,test_rim,
    Function.comp_apply,Sum.map_inl,id_eq] at u v ⊢
  linear_combination u - v

end Sic4.Anchor.Graph

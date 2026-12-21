import Sic4.TernaryWindowGap

/-! Rerooting inside the window after simplifying constant letters. -/
noncomputable section
namespace Sic4.SIC
open Finset

/-- Each off-diagonal letter entering the mark costs a factor of five
when deleted. -/
def markCost (a : Label) (w : List Letter) : ZMod 3 :=
  (w.map fun l => if l.2 = a ∧ l.1 ≠ a then (5 : ZMod 3) else 1).prod

theorem OddMoments.clear_factor {a : Label} {g : List Letter → ZMod 3}
    (h : OddMoments a g) (w v : List Letter) :
    markCost a w * g (w ++ v) = g (clearMark a w ++ v) := by
  induction w generalizing v with
  | nil => simp [markCost,clearMark]
  | cons l w ih =>
    obtain ⟨i,j⟩ := l
    by_cases ia : i = a
    · subst i
      simpa [clearMark,markCost,h.1.2.2.1] using ih v
    by_cases ja : j = a
    · subst j
      have e := h.attach i (w ++ v)
      rw [if_neg ia] at e
      simp only [clearMark,List.filter_cons, ne_eq, not_true_eq_false, and_false,
        decide_false, List.cons_append, markCost, List.map_cons,List.prod_cons,
        ia, not_false_eq_true,and_self,if_true]
      rw [mul_comm (5:ZMod 3),mul_assoc,e]
      exact ih v
    have slide (r : List Letter) : g ((i,j)::(r ++ v)) = g (r ++ (i,j)::v) :=
      h.1.1 _ _ List.perm_middle.symm
    simp only [clearMark,markCost,List.filter_cons,List.map_cons,List.prod_cons,List.cons_append,
      ia,ja,ne_eq,not_false_eq_true,and_self,decide_true,if_true,false_and,if_false,one_mul]
    rw [slide,slide]
    exact ih ((i,j)::v)

/-- Test the degree after the constant anchor contacts have been removed. -/
def ShortMoves (a : Label) (D : ℕ) (f : Window D → ZMod 3) : Prop :=
  ∀ (σ : Equiv.Perm Label) (w : Window D)
    (fit : (clearMark a (reroot a σ w.val)).length ≤ D),
    (edgeFactor a w.val : ZMod 3) * f ⟨clearMark a (reroot a σ w.val),fit⟩ =
      markCost a (reroot a σ w.val) * f w

theorem OddMoments.short_moves {a : Label} {g : List Letter → ZMod 3}
    (h : OddMoments a g) (D : ℕ) : ShortMoves a D (fun w => g w.val) := by
  intro σ w _
  have e := h.clear_factor (reroot a σ w.val) []
  rw [List.append_nil,List.append_nil] at e
  dsimp only
  rw [← e,mul_left_comm,h.2.2]

theorem star_move (a c : Label) (ca : c ≠ a) (w : List Letter)
    (star : ∀ l ∈ w, l.1 = c ∧ l.2 ≠ a ∧ l.2 ≠ c) :
    clearMark a (reroot a (Equiv.swap a c) w) = w.map (reverseLetter a) ∧
    markCost a (reroot a (Equiv.swap a c) w) = (edgeFactor a w : ZMod 3) ∧
    (edgeFactor a w : ZMod 3) ≠ 0 := by
  induction w with
  | nil => simp [clearMark,reroot,edgeFactor,markCost]
  | cons l w ih =>
    obtain ⟨i,j⟩ := l
    obtain ⟨ic,ja,jc⟩ : i = c ∧ j ≠ a ∧ j ≠ c := star _ List.mem_cons_self
    subst i
    obtain ⟨move,cost,nz⟩ := ih (fun l hl => star l (List.mem_cons_of_mem _ hl))
    have fix : Equiv.swap a c j = j := Equiv.swap_apply_of_ne_of_ne ja jc
    have re : reroot a (Equiv.swap a c) ((c,j)::w) =
        (c,a)::(a,j)::(j,c)::(reroot a (Equiv.swap a c) w) := by
      simp only [reroot,List.flatMap_cons,Equiv.swap_apply_left,Equiv.swap_apply_right,
        fix,List.cons_append,List.nil_append]
    have factor : (edgeFactor a ((c,j)::w) : ZMod 3) = 5 * (edgeFactor a w : ZMod 3) := by
      simp [edgeFactor,ja]
    refine ⟨?_,?_,by rw [factor]; exact mul_ne_zero (by decide) nz⟩
    · rw [re]
      simpa [clearMark,reverseLetter,ca,ja] using congrArg (List.cons (j,c)) move
    · rw [re,factor]
      simpa [markCost,ca,ja] using congrArg (fun z : ZMod 3 => 5*z) cost

theorem short_star_zero {a : Label} {D : ℕ} {f : Window D → ZMod 3}
    (eq : WindowEquations a D f) (moves : ShortMoves a D f)
    (w : Window D) (c : Label) (ca : c ≠ a)
    (star : ∀ l ∈ w.val, l.1 = c ∧ l.2 ≠ a ∧ l.2 ≠ c) : f w = 0 := by
  obtain ⟨h,scale,nz⟩ := star_move a c ca w.val star
  have fit : (clearMark a (reroot a (Equiv.swap a c) w.val)).length ≤ D := by
    rw [h,List.length_map]
    exact w.property
  have mv := moves (Equiv.swap a c) w fit
  rw [scale] at mv
  have e := mul_left_cancel₀ nz mv
  have r := eq.2.2.2.2.2.2.2.1 w.val w.property
  have ok : (w.val.map (reverseLetter a)).length ≤ D := by rw [List.length_map]; exact w.property
  change (if u : (w.val.map (reverseLetter a)).length ≤ D then f ⟨_,u⟩ else 0) =
    -(if u : w.val.length ≤ D then f ⟨_,u⟩ else 0) at r
  rw [dif_pos ok,dif_pos w.property] at r
  have same : (⟨clearMark a (reroot a (Equiv.swap a c) w.val),fit⟩ : Window D) =
      ⟨w.val.map (reverseLetter a),ok⟩ := Subtype.ext h
  rw [same,r] at e
  exact (show ∀ x : ZMod 3, -x = x → x = 0 by decide) _ e

/-- The extra rows are genuinely stronger at the original degree cap. -/
theorem short_moves_strict :
    ∃ f : Window 2661 → ZMod 3, WindowEquations 0 2661 f ∧ ¬ ShortMoves 0 2661 f := by
  let f (w : Window 2661) := boundary 0 starWord w.val
  let w : Window 2661 := ⟨starWord,star_length.le⟩
  have eq : WindowEquations 0 2661 f :=
    boundary_window 0 1 (by decide) starWord star_mem 2661 star_length (by decide)
  have one : f w = 1 := boundary_one 0 1 (by decide) starWord
    (by rw [star_length]; decide) star_mem
  exact ⟨f,eq,fun m => one_ne_zero (one.symm.trans (short_star_zero eq m w 1 (by decide) star_mem))⟩

/-- A sufficient test with the extra rows. Vanishing of all the required
coordinates is still an explicit premise. -/
theorem uniqueness_of_short_window (a : Label) {D : ℕ} (size : 2661 ≤ D)
    (test : ∀ (A : Finset Label) (f : Window D → ZMod 3), WindowEquations a D f →
      ShortMoves a D f →
      (∀ B ⊂ A, a ∈ B → ∀ u : Window D, LivesOn B u.val → f u = 0) →
      ∀ w : Window D, LocalTarget a A w.val → f w = 0) (S : SIC) : S.IsStandard := by
  by_contra ns
  obtain ⟨r,h,A,w,l,e,z⟩ := local_obstruction a S ns
  have le := l.2.2.2.2.1.2.1.trans size
  exact one_ne_zero (e.symm.trans (test A _ (window_restrict h D) (h.short_moves D)
    (fun B b ha u hu => z B b ha u.val hu) ⟨w,le⟩ l))

end Sic4.SIC

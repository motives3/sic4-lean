import Sic4.TernaryPrimeTest

/-! A finite system of linear equations for an odd obstruction.
Only the entries of length at most D are unknowns. Taking more rows
by increasing D is allowed. -/
noncomputable section
namespace Sic4.SIC
open Finset

abbrev Window (D : ℕ) := {w : List Letter // w.length ≤ D}

private def atWord {D : ℕ} (f : Window D → ZMod 3) (w : List Letter) : ZMod 3 :=
  if h : w.length ≤ D then f ⟨w,h⟩ else 0

def WindowEquations (a : Label) (D : ℕ) (f : Window D → ZMod 3) : Prop :=
  let g := atWord f
  (∀ w : List Letter, w.length ≤ D → ∀ w', w.Perm w' → g w = g w') ∧
  (∀ i (w : List Letter), w.length + 1 ≤ D → g ((i,i)::w) = g w) ∧
  (∀ i (w : List Letter), w.length + 1 ≤ D → g ((a,i)::w) = g w) ∧
  (∀ i j (w : List Letter), w.length + 2 ≤ D → i ≠ j → 5 * g ((i,j)::(j,i)::w) = g w) ∧
  (∀ i j (w : List Letter), w.length + 2 ≤ D → ∑ k, g ((i,k)::(k,j)::w) = 4 * g ((i,j)::w)) ∧
  (∀ i j k l (w : List Letter), w.length + 4 ≤ D → 5 * (∑ u, g ((i,u)::(u,j)::(k,u)::(u,l)::w)) =
    4 * (g ((i,l)::(k,j)::w) + g ((i,j)::(k,l)::w))) ∧
  (∀ p q (w : List Letter), w.length + 5 ≤ D → ∑ σ : Equiv.Perm (Fin 5),
    ((Equiv.Perm.sign σ : ℤ) : ZMod 3) * g (minorWord p q σ ++ w) = 0) ∧
  (∀ w : List Letter, w.length ≤ D → g (w.map (reverseLetter a)) = -g w) ∧
  (∀ (σ : Equiv.Perm Label) (w : List Letter), 3*w.length ≤ D →
    ↑(edgeFactor a w) * g (reroot a σ w) = g w)

private theorem reroot_length (a : Label) (σ : Equiv.Perm Label) (w : List Letter) :
    (reroot a σ w).length = 3*w.length := by
  induction w with
  | nil => rfl
  | cons l w ih =>
    rw [reroot,List.flatMap_cons,List.length_append]
    change 3 + (reroot a σ w).length = 3*(w.length+1)
    omega

theorem window_finite (D : ℕ) : Finite (Window D) := finite_short_words Letter D

theorem window_restrict {a : Label} {g : List Letter → ZMod 3}
    (h : OddMoments a g) (D : ℕ) : WindowEquations a D (fun w => g w.val) := by
  obtain ⟨⟨per,diag,mark,opp,sq,pol,det⟩,rev,move⟩ := h
  let f : Window D → ZMod 3 := fun w => g w.val
  have fit (w : List Letter) (hw : w.length ≤ D) : atWord f w = g w := dif_pos hw
  change WindowEquations a D f
  unfold WindowEquations
  dsimp only
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro w hw v hv
    rw [fit _ hw,fit _ (hv.length_eq ▸ hw),per _ _ hv]
  · intro i w hw
    rw [fit ((i,i)::w) hw,fit w (by omega),diag]
  · intro i w hw
    rw [fit ((a,i)::w) hw,fit w (by omega),mark]
  · intro i j w hw ne
    rw [fit ((i,j)::(j,i)::w) hw,fit w (by omega),opp _ _ w ne]
  · intro i j w hw
    have e (k) := fit ((i,k)::(k,j)::w) hw
    simp only [e,sq,fit ((i,j)::w) (by simp only [List.length_cons]; omega)]
  · intro i j k l w hw
    have e (k' : Label) := fit ((i,k')::(k',j)::(k,k')::(k',l)::w) hw
    have e' (x y : Letter) := fit (x::y::w) (by simp only [List.length_cons]; omega)
    simp only [e,pol,e']
  · intro p q w hw
    have e (σ) := fit (minorWord p q σ ++ w)
      (by simp only [List.length_append,minorWord,List.length_ofFn]; omega)
    simp only [e,det]
  · intro w hw
    rw [fit _ (by rwa [List.length_map]),fit _ hw,rev]
  · intro σ w hw
    rw [fit _ (by rwa [reroot_length]),fit w (by omega),move]

/-- Every solution of the finite system must vanish only on the indicated
target words. Full column rank of the system is unnecessary. -/
theorem uniqueness_of_window (a : Label) {D : ℕ} (size : 58800 ≤ D)
    (test : ∀ f : Window D → ZMod 3, WindowEquations a D f →
      ∀ w : Window D, AdmissibleWord a w.val → f w = 0) (S : SIC) : S.IsStandard := by
  apply uniqueness_of_odd_test a _ S
  intro r h w hw
  exact test _ (window_restrict h D) ⟨w,hw.1.trans size⟩ hw

/-- A nonzero target can be taken to have at most 45 active letters. -/
theorem sparse_prime_obstruction (a : Label) (S : SIC) (ns : ¬ S.IsStandard) :
    ∃ r : List Letter → ZMod 3, OddMoments a r ∧ ∃ w, SparseWord a w ∧ r w = 1 := by
  obtain ⟨V,h3,_⟩ := common_place_three
  letI := h3
  obtain ⟨g,h,w,l,e⟩ := sparse_odd_obstruction V a S ns
  obtain ⟨r,rh,re⟩ := odd_prime h e
  exact ⟨r,rh,w,l,re⟩

/-- Only target coordinates satisfying the divisor bound need to vanish.
The window controls which equations are available in the test. -/
theorem uniqueness_of_sparse_window (a : Label) {D : ℕ} (size : 2661 ≤ D)
    (test : ∀ f : Window D → ZMod 3, WindowEquations a D f →
      ∀ w : Window D, SparseWord a w.val → f w = 0) (S : SIC) : S.IsStandard := by
  by_contra ns
  obtain ⟨r,h,w,l,e⟩ := sparse_prime_obstruction a S ns
  exact one_ne_zero (e.symm.trans (test _ (window_restrict h D) ⟨w,l.2.1.trans size⟩ l))

end Sic4.SIC

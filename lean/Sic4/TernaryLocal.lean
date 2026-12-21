import Sic4.TernaryLast

/-! A support-sensitive finite linear criterion. The witness has both
the divisor bound and a minimal set of labels containing the mark. -/
noncomputable section
namespace Sic4.SIC
open IsLocalRing Finset

/-- On a minimal support a removable label can occur in just one or
two paths only in the exceptional congruence class. Paths may start or
end at the mark. The incident anchor letters are removed before comparison. -/
def LocalTarget (a : Label) (A : Finset Label) (w : List Letter) : Prop :=
  a ∈ A ∧ 4 ≤ A.card ∧ A.card ≤ 14 ∧ LivesOn A w ∧ SparseWord a w ∧
  ∀ x ∈ A, x ≠ a → ∀ v, LivesOn (A.erase x) v →
    ∀ i ∈ A.erase x, ∀ j ∈ A.erase x,
    (w.Perm (clearMark a ((i,x)::(x,j)::v)) ∨
      ∃ k ∈ A.erase x, ∃ l ∈ A.erase x,
        w.Perm (clearMark a ((i,x)::(x,j)::(k,x)::(x,l)::v))) →
      A.card % 3 = 2

theorem OddMoments.local_target {a : Label} {A : Finset Label} {g : List Letter → ZMod 3}
    (h : OddMoments a g) (root : a ∈ A) {w : List Letter} (base : LivesOn A w)
    (sp : SparseWord a w) (nz : g w ≠ 0)
    (dead : ∀ B ⊂ A, a ∈ B → ∀ u, LivesOn B u → g u = 0) :
    LocalTarget a A w := by
  have lower := h.small root base sp nz
  have root' (x : Label) (e : x ≠ a) : a ∈ A.erase x := mem_erase.mpr ⟨e.symm,root⟩
  have high : A.card ≤ 14 := by
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (A.erase a).card by rw [card_erase_of_mem root]; omega)
    obtain ⟨xa,xA⟩ := mem_erase.mp hx
    have count := h.last_labels (root' x xa) (notMem_erase x A)
      (dead _ (erase_ssubset xA) (root' x xa))
      (show LivesOn (insert x (A.erase x)) w by rwa [insert_erase xA]) nz
    rw [card_erase_of_mem xA] at count
    omega
  refine ⟨root,lower,high,base,sp,?_⟩
  intro x hx xa v hv i hi j hj alt
  have z := dead _ (erase_ssubset hx) (root' x xa)
  have live (u) (p : w.Perm (clearMark a u)) : g u ≠ 0 :=
    (h.clear_ne u).mp (by rwa [← h.1.1 _ _ p])
  have e : (16 - (A.erase x).card) % 3 = 0 := by
    rcases alt with p | ⟨k,hk,l,hl,p⟩
    · exact h.contract_one (root' x xa) (notMem_erase x A) z hv hi hj (live _ p)
    · exact h.contract_two (root' x xa) (notMem_erase x A) z hv hi hj hk hl (live _ p)
  rw [card_erase_of_mem hx] at e
  omega

/-- The normalization survives projection to the prime field. In
particular, zero coordinates on smaller sets of labels remain zero. -/
theorem local_obstruction (a : Label) (S : SIC) (ns : ¬ S.IsStandard) :
    ∃ r : List Letter → ZMod 3, OddMoments a r ∧
      ∃ (A : Finset Label) (w : List Letter), LocalTarget a A w ∧ r w = 1 ∧
        ∀ B ⊂ A, a ∈ B → ∀ u, LivesOn B u → r u = 0 := by
  obtain ⟨V,h3,_⟩ := common_place_three
  letI := h3
  obtain ⟨g,hg,A,root,w,base,sp,one,dead⟩ := minimal_odd_obstruction V a S ns
  let F := ResidueField V
  letI : Algebra (ZMod 3) F := ZMod.algebra _ _
  let f := Algebra.linearMap (ZMod 3) F
  have inj : Function.Injective f := (algebraMap (ZMod 3) F).injective
  obtain ⟨l,e⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr inj)
  let r := l.toAddMonoidHom ∘ g
  have h : OddMoments a r := odd_map hg l.toAddMonoidHom
  have zero : ∀ B ⊂ A, a ∈ B → ∀ u, LivesOn B u → r u = 0 := by
    intro B b ha u hu
    exact (congrArg l.toAddMonoidHom (dead B b ha u hu)).trans (map_zero _)
  have rw1 : r w = 1 := by
    change l (g w) = _
    rw [one]
    have z : f 1 = 1 := map_one (algebraMap (ZMod 3) F)
    rw [← z]
    exact DFunLike.congr_fun e 1
  exact ⟨r,h,A,w,h.local_target root base sp (rw1.trans_ne one_ne_zero) zero,rw1,zero⟩

/-- For each allowed set A, impose the additional zero rows from its
proper subsets. Only the indicated targets on A must vanish. -/
theorem uniqueness_of_local_window (a : Label) {D : ℕ} (size : 2661 ≤ D)
    (test : ∀ (A : Finset Label) (f : Window D → ZMod 3), WindowEquations a D f →
      (∀ B ⊂ A, a ∈ B → ∀ u : Window D, LivesOn B u.val → f u = 0) →
      ∀ w : Window D, LocalTarget a A w.val → f w = 0) (S : SIC) : S.IsStandard := by
  by_contra ns
  obtain ⟨r,h,A,w,l,e,z⟩ := local_obstruction a S ns
  have le := l.2.2.2.2.1.2.1.trans size
  exact one_ne_zero (e.symm.trans (test A _ (window_restrict h D)
    (fun B b ha u hu => z B b ha u.val hu) ⟨w,le⟩ l))

end Sic4.SIC

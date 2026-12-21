import Sic4.Main

/-! Count distinct permutations, including conjugate-linear isometries.
No label permutation can occur with both parities. -/

noncomputable section
namespace Sic4.SIC
variable (S : SIC)

def antiPerm (σ : Equiv.Perm Label) : Prop := ∃ U : Mat, S.AntiVia U σ

def extendedPerm (σ : Equiv.Perm Label) : Prop := σ ∈ S.symmetryGroup ∨ S.antiPerm σ

theorem anti_coset (ρ : Equiv.Perm Label) (h : S.antiPerm ρ) (σ : Equiv.Perm Label) :
    S.antiPerm (σ * ρ) ↔ σ ∈ S.symmetryGroup := by
  obtain ⟨_,d⟩ := h
  rw [antiPerm, S.anti_iff_triple _ 0, S.mem_symmetryGroup_iff_triple σ (ρ 0)]
  constructor
  · intro f i j
    have hh := f (ρ.symm i) (ρ.symm j)
    rw [d.triples] at hh
    simpa only [Equiv.Perm.mul_apply, Equiv.apply_symm_apply] using hh
  · intro f i j
    rw [d.triples]
    exact f (ρ i) (ρ j)

theorem anti_disjoint (σ : Equiv.Perm Label) (h : S.antiPerm σ) : σ ∉ S.symmetryGroup := by
  intro u
  have one := (S.anti_coset σ h σ⁻¹).mpr (S.symmetryGroup.inv_mem u)
  rw [inv_mul_cancel] at one
  obtain ⟨_,d⟩ := one
  have eq := d.four (by simp)
  simp [fixed,Label] at eq

def antiEquiv (ρ : Equiv.Perm Label) (h : S.antiPerm ρ) :
    S.symmetryGroup ≃ {σ : Equiv.Perm Label // S.antiPerm σ} where
  toFun g := ⟨g.val * ρ, (S.anti_coset ρ h g.val).mpr g.property⟩
  invFun σ := ⟨σ.val * ρ⁻¹, (S.anti_coset ρ h _).mp (by simpa using σ.property)⟩
  left_inv g := by apply Subtype.ext; simp
  right_inv σ := by apply Subtype.ext; simp

def extendedEquiv :
    (S.symmetryGroup ⊕ {σ : Equiv.Perm Label // S.antiPerm σ}) ≃
    {σ : Equiv.Perm Label // S.extendedPerm σ} := by
  classical
  refine Equiv.ofBijective (Sum.elim (fun g => ⟨g.val, Or.inl g.property⟩)
    (fun a => ⟨a.val, Or.inr a.property⟩)) ⟨?_,?_⟩
  · rintro (g|a) (k|b) he
    · have h : g.val = k.val := congrArg (fun x : {σ // S.extendedPerm σ} => x.val) he
      exact congrArg Sum.inl (Subtype.ext h)
    · have h : g.val = b.val := congrArg (fun x : {σ // S.extendedPerm σ} => x.val) he
      exact (S.anti_disjoint _ b.property (h ▸ g.property)).elim
    · have h : a.val = k.val := congrArg (fun x : {σ // S.extendedPerm σ} => x.val) he
      exact (S.anti_disjoint _ a.property (h.symm ▸ k.property)).elim
    · have h : a.val = b.val := congrArg (fun x : {σ // S.extendedPerm σ} => x.val) he
      exact congrArg Sum.inr (Subtype.ext h)
  · rintro ⟨σ,h|h⟩
    · exact ⟨Sum.inl ⟨σ,h⟩,rfl⟩
    · exact ⟨Sum.inr ⟨σ,h⟩,rfl⟩

theorem extended_count :
    (S.IsStandard ∧ Nat.card {σ // S.extendedPerm σ} = 96) ∨
    (¬ S.IsStandard ∧ Nat.card {σ // S.extendedPerm σ} = 1) := by
  rw [← Nat.card_congr S.extendedEquiv, Nat.card_sum]
  by_cases e : S.IsStandard
  · obtain ⟨U,ρ,d⟩ := S.standard_iff_anti.mp e
    left
    rw [← Nat.card_congr (S.antiEquiv ρ ⟨U,d⟩), e.order]
    exact ⟨e,rfl⟩
  · haveI : IsEmpty {σ // S.antiPerm σ} :=
      ⟨fun ⟨σ,_,d⟩ => e d.standard⟩
    right
    have hz : Nat.card {σ // S.antiPerm σ} = 0 := Nat.card_of_isEmpty
    rw [hz, (S.exceptional e).1]
    exact ⟨e,rfl⟩

end Sic4.SIC

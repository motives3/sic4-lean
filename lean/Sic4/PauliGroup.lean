import Sic4.Classification

/-! Any two commuting permutation involutions in the SIC symmetry group
admit a simultaneous translation model. Their subgroup fixes a left coset
of the Weyl translation subgroup, since the index is odd. -/
namespace Sic4.SIC
open MulAction

private theorem klein_containment {G : Type} [Group G] (x y : G)
    (hx : x^2 = 1) (hy : y^2 = 1) (hc : Commute x y) :
    ∃ H : Subgroup G, IsPGroup 2 H ∧ x ∈ H ∧ y ∈ H := by
  let P (g : G) := g = 1 ∨ g = x ∨ g = y ∨ g = x*y
  have sqg (g : G) (hg : P g) : g^2 = 1 := by
    rcases hg with rfl | rfl | rfl | rfl
    · exact one_pow _
    · exact hx
    · exact hy
    · rw [hc.mul_pow, hx, hy, one_mul]
  have px (g : G) (hg : P g) : P (x*g) := by
    rcases hg with rfl | rfl | rfl | rfl
    · exact Or.inr (Or.inl (mul_one x))
    · exact Or.inl (by rw [← sq, hx])
    · exact Or.inr (Or.inr (Or.inr rfl))
    · exact Or.inr (Or.inr (Or.inl (by rw [← mul_assoc, ← sq, hx, one_mul])))
  have py (g : G) (hg : P g) : P (y*g) := by
    rcases hg with rfl | rfl | rfl | rfl
    · exact Or.inr (Or.inr (Or.inl (mul_one y)))
    · exact Or.inr (Or.inr (Or.inr hc.eq.symm))
    · exact Or.inl (by rw [← sq, hy])
    · exact Or.inr (Or.inl (by rw [← mul_assoc, ← hc.eq, mul_assoc, ← sq, hy, mul_one]))
  let H : Subgroup G :=
    { carrier := {g | P g}
      one_mem' := Or.inl rfl
      mul_mem' := by
        intro a b ha hb
        change P a at ha
        rcases ha with rfl | rfl | rfl | rfl
        · rw [one_mul]; exact hb
        · exact px _ hb
        · exact py _ hb
        · rw [mul_assoc]; exact px _ (py _ hb)
      inv_mem' := by
        intro g hg
        have h : g⁻¹ = g := inv_eq_of_mul_eq_one_right (by rw [← sq, sqg g hg])
        rw [h]; exact hg }
  refine ⟨H, ?_, Or.inr (Or.inl rfl), Or.inr (Or.inr (Or.inl rfl))⟩
  intro g
  exact ⟨1, Subtype.ext (sqg g.val g.property)⟩

private theorem common_coset {G : Type} [Group G] (A : Subgroup G) (ha : A.index = 3)
    (x y : G) (hx : x^2 = 1) (hy : y^2 = 1) (hc : Commute x y) :
    ∃ g : G, g⁻¹ * x * g ∈ A ∧ g⁻¹ * y * g ∈ A := by
  obtain ⟨H, hp, xm, ym⟩ := klein_containment x y hx hy hc
  have no : ¬2 ∣ Nat.card (G ⧸ A) := by rw [← A.index_eq_card, ha]; decide
  obtain ⟨p, h⟩ := hp.nonempty_fixed_point_of_prime_not_dvd_card (G ⧸ A) no
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective p
  have mem (a : G) (he : a ∈ H) : g⁻¹*a*g ∈ A := by
    rw [mul_assoc]
    apply QuotientGroup.eq.mp
    exact (h (⟨a, he⟩ : H)).symm
  exact ⟨g, mem _ xm, mem _ ym⟩

private theorem grid_subgroup (S : SIC) (h : S.IsStandard) :
    ∃ A : Subgroup S.symmetryGroup, A.index = 3 ∧
      (∀ a ∈ A, ∀ b ∈ A, Commute a b) ∧
      ∀ a ∈ A, a^2 = 1 → ∃ b ∈ A, b^2 = a := by
  obtain ⟨e, he⟩ := h.weyl.translations
  choose g hg act using he
  let f (p : Fin 4 × Fin 4) : S.symmetryGroup := ⟨g p, hg p⟩
  have hi : Function.Injective f := by
    intro p q eq
    have r := congrArg (fun u : S.symmetryGroup => u.val (e 0)) eq
    change g p (e 0) = g q (e 0) at r
    rw [act, act, add_zero, add_zero] at r
    exact e.injective r
  have h0 : f 0 = 1 := by
    apply Subtype.ext
    apply Equiv.Perm.ext
    intro i
    obtain ⟨k, rfl⟩ := e.surjective i
    change g 0 (e k) = e k
    rw [act, zero_add]
  have add (p q : Fin 4 × Fin 4) : f (p+q) = f p * f q := by
    apply Subtype.ext
    apply Equiv.Perm.ext
    intro i
    obtain ⟨k, rfl⟩ := e.surjective i
    change g (p+q) (e k) = g p (g q (e k))
    rw [act, act, act, add_assoc]
  let A : Subgroup S.symmetryGroup :=
    { carrier := Set.range f
      one_mem' := ⟨_, h0⟩
      mul_mem' := by rintro x y ⟨p,rfl⟩ ⟨q,rfl⟩; exact ⟨_, add p q⟩
      inv_mem' := by
        rintro x ⟨p,rfl⟩
        exact ⟨-p, eq_inv_of_mul_eq_one_left (by rw [← add, neg_add_cancel, h0])⟩ }
  refine ⟨A, ?_, ?_, ?_⟩
  · have size : Nat.card A = 16 := by
      exact (Nat.card_congr (Equiv.ofInjective f hi)).symm.trans (by
        rw [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin])
    have hi' := A.index_mul_card
    rw [size, h.order] at hi'
    omega
  · rintro a ⟨p,rfl⟩ b ⟨q,rfl⟩
    exact (add p q).symm.trans ((congrArg f (add_comm p q)).trans (add q p))
  · rintro a ⟨p,rfl⟩ hp
    have dbl : p+p = 0 := hi (by rw [add, ← sq, hp, h0])
    have even : ∀ i : Fin 4, i+i = 0 → ∃ j : Fin 4, j+j = i := by decide
    obtain ⟨j, hj⟩ := even p.1 (congrArg Prod.fst dbl)
    obtain ⟨k, hk⟩ := even p.2 (congrArg Prod.snd dbl)
    have eq : (j,k)+(j,k) = p := Prod.ext hj hk
    exact ⟨f (j,k), ⟨_, rfl⟩, by rw [sq, ← add, eq]⟩

/-- A permutation square root of the first involution can be chosen
to commute with the second. -/
theorem commuting_square_root (S : SIC) (h : S.IsStandard)
    (σ τ : Equiv.Perm Label) (hs : σ ∈ S.symmetryGroup) (ht : τ ∈ S.symmetryGroup)
    (hx : σ^2 = 1) (hy : τ^2 = 1) (hc : Commute σ τ) :
    ∃ g ∈ S.symmetryGroup, g^2 = σ ∧ Commute g τ := by
  let x : S.symmetryGroup := ⟨σ,hs⟩
  let y : S.symmetryGroup := ⟨τ,ht⟩
  obtain ⟨A, ha, comm, even⟩ := grid_subgroup S h
  obtain ⟨g, gx, gy⟩ := common_coset A ha x y (Subtype.ext hx) (Subtype.ext hy)
    (Subtype.ext hc.eq)
  let f := MulAut.conj g⁻¹
  have sqx : (g⁻¹*x*g)^2 = 1 := by
    have hh := map_pow f x 2
    rw [show x^2 = 1 from Subtype.ext hx, map_one] at hh
    simpa [f, MulAut.conj_apply] using hh.symm
  obtain ⟨b, hb, he⟩ := even _ gx sqx
  have eq : f x = b^2 := by simpa [f, MulAut.conj_apply] using he.symm
  have ce : Commute b (f y) := by simpa [f, MulAut.conj_apply] using comm _ hb _ gy
  have p := congrArg f.symm eq
  rw [f.symm_apply_apply, map_pow] at p
  have q := ce.map f.symm
  rw [f.symm_apply_apply] at q
  exact ⟨(f.symm b).val, (f.symm b).property, congrArg Subtype.val p.symm,
    congrArg Subtype.val q.eq⟩


/-- In a group of order 48 with a Weyl translation subgroup, every
involution lies in that subgroup: it is a square of an element of
order dividing four, hence acts trivially on the three cosets. -/
private theorem mem_grid {S : SIC} (h : S.IsStandard) (A : Subgroup S.symmetryGroup)
    (hi : A.index = 3) (x : S.symmetryGroup) (hx : x^2 = 1) : x ∈ A := by
  have per : x.val^2 = 1 := congrArg Subtype.val hx
  obtain ⟨g, hg, gs, _⟩ := S.commuting_square_root h _ _ x.property x.property per per
    (Commute.refl _)
  let y : S.symmetryGroup := ⟨g, hg⟩
  have yy : y^2 = x := Subtype.ext gs
  let f := MulAction.toPermHom S.symmetryGroup (S.symmetryGroup ⧸ A)
  have size : Nat.card (Equiv.Perm (S.symmetryGroup ⧸ A)) = 6 := by
    classical
    letI := Fintype.ofFinite (S.symmetryGroup ⧸ A)
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, ← Nat.card_eq_fintype_card,
      ← A.index_eq_card, hi]
    decide
  have six : (f y)^Nat.card (Equiv.Perm (S.symmetryGroup ⧸ A)) = 1 := pow_card_eq_one'
  rw [size, show 6 = 2*2+2 from rfl, pow_add, pow_mul, ← map_pow, yy, ← map_pow, hx,
    map_one, one_mul] at six
  have eq : ((1 : S.symmetryGroup) : S.symmetryGroup ⧸ A) =
      ((x * 1 : S.symmetryGroup) : S.symmetryGroup ⧸ A) :=
    congrArg (fun p : Equiv.Perm (S.symmetryGroup ⧸ A) => p (1 : S.symmetryGroup)) six.symm
  simpa only [inv_one, one_mul, mul_one] using QuotientGroup.eq.mp eq

theorem permutation_involutions_commute (S : SIC)
    (σ τ : Equiv.Perm Label) (hs : σ ∈ S.symmetryGroup) (ht : τ ∈ S.symmetryGroup)
    (hx : σ^2 = 1) (hy : τ^2 = 1) : Commute σ τ := by
  by_cases hn : σ = 1
  · rw [hn]; exact Commute.one_left _
  have h := S.standard_of_symmetry σ hs hn
  obtain ⟨A, ha, comm, _⟩ := grid_subgroup S h
  have a := mem_grid h A ha ⟨σ, hs⟩ (Subtype.ext hx)
  have b := mem_grid h A ha ⟨τ, ht⟩ (Subtype.ext hy)
  exact congrArg Subtype.val (comm _ a _ b).eq

end Sic4.SIC

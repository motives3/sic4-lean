import Sic4.GroupKernel

/-! A commuting pair exists in every transitive unitary symmetry group.
The proof does not need the classification of groups of order eight. -/

noncomputable section
namespace Sic4.SIC
open Matrix MulAction
open scoped Matrix

variable {S : SIC} {A : Subgroup (Equiv.Perm Label)}

namespace LiftFamily
variable (F : LiftFamily S A)

private theorem third_element (H : Subgroup A) (hn : Nat.card H = 8) (z : A) :
    ∃ a ∈ H, a ≠ 1 ∧ a ≠ z := by
  classical
  by_contra! h
  let f : H → Bool := fun a => decide (a.val = 1)
  have hi : Function.Injective f := by
    intro a b eq
    apply Subtype.ext
    by_cases ha : a.val = 1 <;> by_cases hb : b.val = 1
    · exact ha.trans hb.symm
    · simp only [f, ha, hb, decide_true, decide_false] at eq
      contradiction
    · simp only [f, ha, hb, decide_true, decide_false] at eq
      contradiction
    · exact (h a.val a.property ha).trans (h b.val b.property hb).symm
  have hh := Nat.card_le_card_of_injective f hi
  rw [hn, Nat.card_eq_fintype_card, Fintype.card_bool] at hh
  omega

/-- If the order-eight kernel had a unique involution, every other
nonidentity element would have order four and square to that involution.
An anticommuting lift then produces a pair whose product has square one. -/
theorem second_involution (ha : A ≤ S.symmetryGroup) (hc : Nat.card A = 16)
    (z : A) (hz : z ∈ Subgroup.center A) (ho : orderOf z = 2) :
    ∃ w ∈ F.fixes (F.U z), w ≠ z ∧ orderOf w = 2 := by
  let H := F.fixes (F.U z)
  have h8 : Nat.card H = 8 := (F.sign_kernel ha hc z hz ho).2
  by_contra! no
  have sqone (g : A) (hg : g ∈ H) (h1 : g^2 = 1) : g = 1 ∨ g = z := by
    by_cases h : g = 1
    · exact Or.inl h
    · exact Or.inr (by by_contra hn; exact no g hg hn (orderOf_eq_prime h1 h))
  have four (g : A) (hg : g ∈ H) (gn : g ≠ 1) (gz : g ≠ z) :
      orderOf g = 4 ∧ g^2 = z := by
    have le := (F.kernel_order_bound ha hc z hz ho g hg gn gz).1
    have hd := H.orderOf_dvd_natCard hg
    rw [h8] at hd
    have h1 : orderOf g ≠ 1 := mt orderOf_eq_one_iff.mp gn
    have h2 := no g hg gz
    have h4 : orderOf g = 4 := by
      have ex : ∀ n : ℕ, n ≤ 4 → n ∣ 8 → n ≠ 1 → n ≠ 2 → n = 4 := by
        intro n l
        interval_cases n <;> decide
      exact ex _ le hd h1 h2
    have hsq : (g^2)^2 = 1 := by rw [← pow_mul, show 2*2 = 4 from rfl, ← h4, pow_orderOf_eq_one]
    exact ⟨h4, (sqone _ (H.pow_mem hg 2) hsq).resolve_left fun e => h2 (orderOf_eq_prime e gn)⟩
  obtain ⟨a, ak, an, az⟩ := third_element H h8 z
  obtain ⟨ao, asq⟩ := four a ak an az
  obtain ⟨b, bk, bout, anti⟩ := F.kernel_anti ha hc z hz ho a ak ao
  have za : z ∈ F.fixes (F.U a) :=
    (F.rho_fixed z _).mpr ((F.rho_fixed a _).mp ak).symm
  have bn : b ≠ 1 := by intro e; exact bout (e.symm ▸ (F.fixes (F.U a)).one_mem)
  have bz : b ≠ z := by intro e; exact bout (e.symm ▸ za)
  have bsq := (four b bk bn bz).2
  have bad : a*b ∉ F.fixes (F.U a) := by
    rw [(F.fixes (F.U a)).mul_mem_cancel_left (F.self_mem a)]
    exact bout
  have p : (a*b)^2 = 1 := by
    rw [(F.anti_commutes a b anti).mul_pow, asq, bsq, ← sq, ← ho, pow_orderOf_eq_one]
  rcases sqone _ (H.mul_mem ak bk) p with e | e
  · rw [e] at bad
    exact bad (F.fixes (F.U a)).one_mem
  · rw [e] at bad
    exact bad za

end LiftFamily

/-- Transitivity alone supplies distinct commuting involutions with
commuting unitary lifts, even when the group is nonabelian. -/
theorem commuting_involutions (S : SIC) {G : Subgroup (Equiv.Perm Label)}
    (hG : G ≤ S.symmetryGroup) (ht : IsPretransitive G Label) :
    ∃ σ ∈ G, ∃ τ ∈ G, orderOf σ = 2 ∧ orderOf τ = 2 ∧ σ ≠ τ ∧ Commute σ τ ∧
    ∃ U V : Mat, Uᴴ * U = 1 ∧ Vᴴ * V = 1 ∧ S.PermutesRays U σ ∧
      S.PermutesRays V τ ∧ U * V = V * U := by
  obtain ⟨A, hle, hc, _⟩ := S.regular_subgroup hG ht
  have ha := hle.trans hG
  obtain ⟨F⟩ := liftFamily_exists ha
  obtain ⟨z, hz, ho⟩ := central_involution hc
  obtain ⟨w, hw, hn, hwo⟩ := F.second_involution ha hc z hz ho
  refine ⟨w.val, hle w.property, z.val, hle z.property, ?_, ?_, ?_, ?_, F.U w, F.U z,
    F.unit w, F.unit z, F.rays w, F.rays z, (F.rho_fixed w _).mp hw⟩
  · rw [Subgroup.orderOf_coe, hwo]
  · rw [Subgroup.orderOf_coe, ho]
  · exact fun eq => hn (Subtype.ext eq)
  · exact congrArg Subtype.val (Subgroup.mem_center_iff.mp hz w)

end Sic4.SIC

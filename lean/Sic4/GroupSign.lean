import Sic4.GroupSylow

/-! The sign action associated to a central involution of a regular group.
The unitary representatives can be chosen independently, with arbitrary phases. -/

noncomputable section
namespace Sic4.SIC
open Matrix
open scoped Matrix

structure LiftFamily (S : SIC) (A : Subgroup (Equiv.Perm Label)) where
  U : A → Mat
  unit : ∀ g, (U g)ᴴ * U g = 1
  rays : ∀ g, S.PermutesRays (U g) g.val

variable {S : SIC} {A : Subgroup (Equiv.Perm Label)}

theorem liftFamily_exists (ha : A ≤ S.symmetryGroup) : Nonempty (LiftFamily S A) := by
  have hh (g : A) := (S.mem_symmetryGroup g.val).mp (ha g.property)
  choose U hu hr using hh
  exact ⟨⟨U, hu, hr⟩⟩

namespace LiftFamily
variable (F : LiftFamily S A)

def rho (g : A) (M : Mat) : Mat := F.U g * M * (F.U g)ᴴ

theorem rev (g : A) : F.U g * (F.U g)ᴴ = 1 := Matrix.mul_eq_one_comm.mp (F.unit g)

theorem rho_trace (g : A) (M : Mat) : (F.rho g M).trace = M.trace := by
  rw [rho, trace_mul_comm, ← Matrix.mul_assoc, F.unit, one_mul]

theorem rho_mul (g : A) (X Y : Mat) : F.rho g (X * Y) = F.rho g X * F.rho g Y := by
  unfold rho
  simp only [← Matrix.mul_assoc]
  rw [Matrix.mul_assoc (F.U g * X) _ (F.U g), F.unit, mul_one]

theorem rho_P (g : A) (i : Label) : F.rho g (S.P i) = S.P (g.val i) :=
  S.projector_action (F.rays g) i

theorem rho_coord (g : A) (M : Mat) (i : Label) :
    (F.rho g M * S.P (g.val i)).trace = (M * S.P i).trace := by
  rw [← F.rho_P, ← F.rho_mul, F.rho_trace]

theorem rho_prod (g h : A) (M : Mat) : F.rho (g*h) M = F.rho g (F.rho h M) := by
  refine (S.coordinates _).symm.trans (Eq.trans ?_ (S.coordinates _))
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨j, rfl⟩ := (g*h).val.surjective i
  rw [F.rho_coord, show (g*h).val j = g.val (h.val j) by rfl, F.rho_coord, F.rho_coord,
    F.rho_trace, F.rho_trace, F.rho_trace]

theorem rho_one (M : Mat) : F.rho 1 M = M := by
  refine (S.coordinates _).symm.trans (Eq.trans ?_ (S.coordinates _))
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [F.rho_trace, show (F.rho 1 M * S.P i).trace = (M * S.P i).trace from F.rho_coord 1 M i]

theorem comm (g : A) (i : Label) : F.U g * S.P i = S.P (g.val i) * F.U g := by
  rw [← S.projector_action (F.rays g) i, Matrix.mul_assoc (F.U g * S.P i), F.unit, mul_one]

theorem rho_fixed (g : A) (M : Mat) :
    F.rho g M = M ↔ F.U g * M = M * F.U g := by
  constructor
  · intro h
    calc
      _ = F.rho g M * F.U g := by rw [rho, Matrix.mul_assoc, F.unit, mul_one]
      _ = _ := by rw [h]
  · intro h
    rw [rho, h, Matrix.mul_assoc, F.rev, mul_one]

def fixes (M : Mat) : Subgroup A where
  carrier := {g | F.rho g M = M}
  one_mem' := F.rho_one M
  mul_mem' := by
    intro g h hg hh
    exact (F.rho_prod g h M).trans ((congrArg (F.rho g) hh).trans hg)
  inv_mem' := by
    intro g hg
    change F.rho g M = M at hg
    change F.rho g⁻¹ M = M
    calc
      _ = F.rho g⁻¹ (F.rho g M) := by rw [hg]
      _ = M := by rw [← F.rho_prod, inv_mul_cancel, F.rho_one]

theorem mem_fixes (g : A) (M : Mat) : g ∈ F.fixes M ↔ F.rho g M = M := Iff.rfl

theorem self_mem (g : A) : g ∈ F.fixes (F.U g) := (F.rho_fixed g _).mpr rfl

theorem invariant_scalar (ha : A ≤ S.symmetryGroup) (hc : Nat.card A = 16)
    (M : Mat) (hm : ∀ g, F.rho g M = M) : ∃ t : ℂ, M = t • (1 : Mat) := by
  let d := (5 * (M * S.P 0).trace - M.trace) / 4
  refine ⟨d * 4, ?_⟩
  calc
    M = ∑ i, d • S.P i := by
      refine (S.coordinates M).symm.trans ?_
      refine Finset.sum_congr rfl fun i _ => ?_
      obtain ⟨g, hg⟩ := (S.regular_action ha hc 0).surjective i
      have hh := F.rho_coord g M 0
      rw [hm, show g.val 0 = i from hg] at hh
      rw [hh]
    _ = _ := by rw [← Finset.smul_sum, S.tight, smul_smul]

theorem rho_sign (z : A) (hz : z ∈ Subgroup.center A) (ho : orderOf z = 2)
    (g : A) : F.rho g (F.U z) = F.U z ∨ F.rho g (F.U z) = -F.U z := by
  have zz : z*z = 1 := by rw [← sq, ← ho, pow_orderOf_eq_one]
  have zzi (i : Label) : z.val (z.val i) = i := congrArg (fun t : A => t.val i) zz
  have cz : g*z = z*g := Subgroup.mem_center_iff.mp hz g
  have eq (i : Label) : F.rho g (F.U z) * S.P i = S.P (z.val i) * F.rho g (F.U z) := by
    obtain ⟨j, rfl⟩ := g.val.surjective i
    have e : g.val (z.val j) = z.val (g.val j) := congrArg (fun t : A => t.val j) cz
    rw [← F.rho_P, ← F.rho_mul, F.comm, F.rho_mul, F.rho_P, e]
  have sqZ (i : Label) : (F.U z * F.U z) * S.P i = S.P i * (F.U z * F.U z) := by
    rw [Matrix.mul_assoc, F.comm, ← Matrix.mul_assoc, F.comm, zzi, Matrix.mul_assoc]
  obtain ⟨c, hc⟩ := S.scalar_of_fixes_all (σ := 1) sqZ (fun _ => rfl)
  have scalar (i : Label) :
      ((F.U z)ᴴ * F.rho g (F.U z)) * S.P i = S.P i * ((F.U z)ᴴ * F.rho g (F.U z)) := by
    rw [Matrix.mul_assoc, eq, ← S.projector_action (F.rays z) i]
    simp only [← Matrix.mul_assoc, F.unit, one_mul]
  obtain ⟨t, ht⟩ := S.scalar_of_fixes_all (σ := 1) scalar (fun _ => rfl)
  have et : F.rho g (F.U z) = t • F.U z := by
    have e := congrArg (fun X => F.U z * X) ht
    dsimp only at e
    rwa [← Matrix.mul_assoc, F.rev, one_mul, mul_smul_comm, mul_one] at e
  have tt : t^2 = (1:ℂ)^2 := by
    have e := F.rho_mul g (F.U z) (F.U z)
    rw [et, smul_mul_assoc, mul_smul_comm, smul_smul, hc, rho, mul_smul_comm, mul_one,
      smul_mul_assoc, F.rev, ← hc] at e
    have n : F.U z * F.U z ≠ 0 := by
      intro q
      have v : (F.U z)ᴴ * (F.U z)ᴴ * (F.U z * F.U z) = 1 := by
        rw [Matrix.mul_assoc, ← Matrix.mul_assoc (F.U z)ᴴ (F.U z), F.unit, one_mul, F.unit]
      rw [q, mul_zero] at v
      exact zero_ne_one v
    rw [sq, one_pow]
    exact (smul_left_injective ℂ n) (e.symm.trans (one_smul ℂ _).symm)
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp tt with h | h
  · exact Or.inl (by rw [et, h, one_smul])
  · exact Or.inr (by rw [et, h, neg_smul, one_smul])


theorem U_ne_zero (a : A) : F.U a ≠ 0 := by
  intro h
  have v := F.unit a
  rw [h, mul_zero] at v
  exact zero_ne_one v

theorem U_traceless (ha : A ≤ S.symmetryGroup) (hc : Nat.card A = 16)
    (a : A) (hn : a ≠ 1) : (F.U a).trace = 0 := by
  have hi : S.PermutesRays 1 1 := fun i => ⟨1, by simp, by simp⟩
  have h := S.orthogonal_lifts ha hc 1 a hn.symm 1 (F.U a) (by simp) (F.unit a) hi (F.rays a)
  simpa only [conjTranspose_one, one_mul] using h

theorem invariant_zero (ha : A ≤ S.symmetryGroup) (hc : Nat.card A = 16)
    (M : Mat) (hm : ∀ g, F.rho g M = M) (ht : M.trace = 0) : M = 0 := by
  obtain ⟨t, rfl⟩ := F.invariant_scalar ha hc M hm
  norm_num [trace_one] at ht
  simp [ht]

theorem rho_neg (g : A) (M : Mat) : F.rho g (-M) = -F.rho g M := by
  simp only [rho, mul_neg, neg_mul]

theorem rho_add (g : A) (M N : Mat) : F.rho g (M + N) = F.rho g M + F.rho g N := by
  simp only [rho, mul_add, add_mul]

theorem sign_kernel (ha : A ≤ S.symmetryGroup) (hc : Nat.card A = 16)
    (z : A) (hz : z ∈ Subgroup.center A) (ho : orderOf z = 2) :
    (F.fixes (F.U z)).index = 2 ∧ Nat.card (F.fixes (F.U z)) = 8 := by
  have hne : z ≠ 1 := by intro e; rw [e, orderOf_one] at ho; contradiction
  have ex : ∃ a : A, F.rho a (F.U z) ≠ F.U z := by
    by_contra! h
    exact F.U_ne_zero z (F.invariant_zero ha hc _ h (F.U_traceless ha hc z hne))
  obtain ⟨a, aout⟩ := ex
  have hi : (F.fixes (F.U z)).index = 2 := by
    refine Subgroup.index_eq_two_iff.mpr ⟨a, fun b => ?_⟩
    rw [xor_iff_iff_not, F.mem_fixes, F.mem_fixes, F.rho_prod,
      (F.rho_sign z hz ho a).resolve_left aout, F.rho_neg]
    constructor
    · intro h q
      rw [q] at h
      exact aout (((F.rho_sign z hz ho a).resolve_left aout).trans h)
    · intro h
      rw [(F.rho_sign z hz ho b).resolve_left h, neg_neg]
  have e := (F.fixes (F.U z)).index_mul_card
  rw [hi, hc] at e
  exact ⟨hi, by omega⟩

end LiftFamily
end Sic4.SIC

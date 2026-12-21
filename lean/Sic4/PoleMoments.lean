import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Rank

/-! Vanishing first and polarized second moments of the leading dyads.
The component bound holds for arbitrary vector families over a field
in which the size of the component is nonzero. -/

namespace Sic4.PoleMoments

open Module

variable {K E ι : Type*} [Field K] [AddCommGroup E] [Module K E] [Fintype ι]

/-- Linear tests on a vector family, including products of different tests. -/
structure Vanishing (K : Type*) [Field K] [Module K E] (T : ι → E) : Prop where
  first : ∀ f : Dual K E, ∑ i, f (T i) = 0
  second : ∀ f g : Dual K E, ∑ i, f (T i) * g (T i) = 0

/-- Every evaluation vector is a linear dependence. The constant vector
is also a dependence. At equality it is an evaluation vector, so the
number of labels vanishes in the field. -/
theorem size_bounds [FiniteDimensional K E] {T : ι → E}
    (h : Vanishing K T) :
    2 * finrank K (Submodule.span K (Set.range T)) ≤ Fintype.card ι ∧
    (2 * finrank K (Submodule.span K (Set.range T)) = Fintype.card ι →
      (Fintype.card ι : K) = 0) := by
  let ev : Dual K E →ₗ[K] (ι → K) := LinearMap.pi fun i => Dual.eval K E (T i)
  let sumT := Fintype.linearCombination K T
  have evalKer : LinearMap.ker ev = (Submodule.span K (Set.range T)).dualAnnihilator := by
    ext f
    rw [LinearMap.mem_ker, Submodule.mem_dualAnnihilator]
    constructor
    · intro he x hx
      have hle : Submodule.span K (Set.range T) ≤ LinearMap.ker f := by
        apply Submodule.span_le.mpr
        rintro _ ⟨i, rfl⟩
        exact congrFun he i
      exact hle hx
    · intro hf
      exact funext fun i => hf _ (Submodule.subset_span (Set.mem_range_self i))
  have incl : LinearMap.range ev ≤ LinearMap.ker sumT := by
    · rintro _ ⟨f, rfl⟩
      rw [LinearMap.mem_ker, ← Module.forall_dual_apply_eq_zero_iff K]
      intro g
      simp only [sumT, Fintype.linearCombination_apply, map_sum, map_smul, smul_eq_mul]
      exact h.second f g
  have sat : LinearMap.range ev = LinearMap.ker sumT → (Fintype.card ι : K) = 0 := by
    · intro he
      have h1 : (fun _ : ι => (1 : K)) ∈ LinearMap.range ev := by
        rw [he, LinearMap.mem_ker, ← Module.forall_dual_apply_eq_zero_iff K]
        intro f
        simpa only [sumT, Fintype.linearCombination_apply, one_smul, map_sum] using h.first f
      obtain ⟨f, hf⟩ := h1
      have hall : ∀ i, f (T i) = 1 := fun i => congrFun hf i
      simpa [hall] using h.first f
  have er := ev.finrank_range_add_finrank_ker
  rw [evalKer, Subspace.dual_finrank_eq] at er
  have sr := sumT.finrank_range_add_finrank_ker
  rw [Module.finrank_fintype_fun_eq_card] at sr
  have rangeT : LinearMap.range sumT = Submodule.span K (Set.range T) :=
    Fintype.range_linearCombination K T
  rw [rangeT] at sr
  have an := Subspace.finrank_add_finrank_dualAnnihilator_eq (Submodule.span K (Set.range T))
  have le := Submodule.finrank_mono incl
  refine ⟨by omega, fun eq => sat ?_⟩
  apply Submodule.eq_of_le_of_finrank_le incl
  omega

theorem size_bound [FiniteDimensional K E] {T : ι → E}
    (h : Vanishing K T) (hc : (Fintype.card ι : K) ≠ 0) :
    2 * finrank K (Submodule.span K (Set.range T)) + 1 ≤ Fintype.card ι :=
  Nat.succ_le_of_lt (lt_of_le_of_ne (size_bounds h).1 (fun e => hc ((size_bounds h).2 e)))

omit [Fintype ι] in
/-- Projection onto one part of a linearly split family. The two
parts need not span the ambient space. -/
theorem component_projection {T : ι → E} {s : Finset ι}
    (hs : Disjoint (Submodule.span K (T '' (s : Set ι)))
      (Submodule.span K (T '' (s : Set ι)ᶜ))) :
    ∃ p : E →ₗ[K] E, (∀ i ∈ s, p (T i) = T i) ∧ (∀ i ∉ s, p (T i) = 0) := by
  let A := Submodule.span K (T '' (s : Set ι))
  let B := Submodule.span K (T '' (s : Set ι)ᶜ)
  let q := B.mkQ.comp A.subtype
  have hq : LinearMap.ker q = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro x hx
    exact Subtype.ext (Submodule.disjoint_def.mp hs x.val x.property
      ((Submodule.Quotient.mk_eq_zero B).mp hx))
  obtain ⟨r, hr⟩ := q.exists_leftInverse_of_injective hq
  refine ⟨A.subtype.comp (r.comp B.mkQ), ?_, ?_⟩
  · intro i hi
    let t : A := ⟨T i, Submodule.subset_span ⟨i, hi, rfl⟩⟩
    exact congrArg A.subtype (LinearMap.congr_fun hr t)
  · intro i hi
    have h0 : B.mkQ (T i) = 0 :=
      (Submodule.Quotient.mk_eq_zero B).mpr (Submodule.subset_span ⟨i, hi, rfl⟩)
    simp only [LinearMap.comp_apply, h0, map_zero]

/-- First and polarized second moments vanish separately on each
direct summand of the span of the dyads. -/
theorem component_moments {T : ι → E} {s : Finset ι} (h : Vanishing K T)
    (hs : Disjoint (Submodule.span K (T '' (s : Set ι)))
      (Submodule.span K (T '' (s : Set ι)ᶜ))) :
    Vanishing K (fun i : s => T i.val) := by
  obtain ⟨p, hp, hz⟩ := component_projection hs
  have local_sum (F : E → K) (h0 : F 0 = 0) :
      ∑ i : s, F (T i.val) = ∑ i, F (p (T i)) := by
    calc
      _ = ∑ i ∈ s, F (T i) := Finset.sum_attach s (fun i => F (T i))
      _ = ∑ i ∈ s, F (p (T i)) := Finset.sum_congr rfl fun i hi => by rw [hp i hi]
      _ = _ := Finset.sum_subset (Finset.subset_univ s) fun i _ hi => by rw [hz i hi, h0]
  constructor
  · intro f
    exact (local_sum f (map_zero f)).trans (h.first (f.comp p))
  · intro f g
    exact (local_sum (fun x => f x * g x) (by simp)).trans (h.second (f.comp p) (g.comp p))

/-- The strict bound on the size of any nonempty matroid component. -/
theorem component_size [FiniteDimensional K E] [CharZero K]
    {T : ι → E} {s : Finset ι} (h : Vanishing K T) (hn : s.Nonempty)
    (hs : Disjoint (Submodule.span K (T '' (s : Set ι)))
      (Submodule.span K (T '' (s : Set ι)ᶜ))) :
    2 * finrank K (Submodule.span K (T '' (s : Set ι))) + 1 ≤ s.card := by
  have hc : (Fintype.card s : K) ≠ 0 := by
    rw [Fintype.card_coe]
    exact Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hn).ne'
  rw [Set.image_eq_range]
  simpa only [Fintype.card_coe] using size_bound (component_moments h hs) hc

/-- In a component, a test supported on a smaller set can be summed
on that set alone. The second test need not have the same support. -/
theorem supported_moments {T : ι → E} {s t : Finset ι}
    (h : Vanishing K T)
    (hs : Disjoint (Submodule.span K (T '' (s : Set ι)))
      (Submodule.span K (T '' (s : Set ι)ᶜ)))
    (ht : t ⊆ s) (f g : Dual K E) (hz : ∀ i ∈ s, i ∉ t → f (T i) = 0) :
    (∑ i ∈ t, f (T i)) = 0 ∧ (∑ i ∈ t, f (T i) * g (T i)) = 0 := by
  have localH := component_moments h hs
  constructor
  · rw [Finset.sum_subset ht hz, ← Finset.sum_attach]
    exact localH.first f
  · rw [Finset.sum_subset ht (fun i hi hnot => by rw [hz i hi hnot, zero_mul]),
      ← Finset.sum_attach]
    exact localH.second f g

section Matrices

variable {κ : Type*} [Fintype κ]

/-- The leading dyad at a label in a factorization `N = X * Y`. -/
def dyad (X : Matrix ι κ K) (Y : Matrix κ ι K) (i : ι) : Matrix κ κ K :=
  fun a b => Y a i * X i b

omit [Fintype ι] in
/-- Evaluating the dyad on exterior factors gives the two-step product. -/
theorem two_step (X : Matrix ι κ K) (Y : Matrix κ ι K) (i a b : ι) :
    (X * dyad X Y i * Y) a b = (X * Y) a i * (X * Y) i b := by
  simp only [Matrix.mul_apply, dyad, Finset.sum_mul, Finset.mul_sum, mul_assoc]

/-- Full rank of the product makes evaluation on the two factor lists
injective even when no principal pivot has been chosen. -/
theorem sandwich_injective {X : Matrix ι κ K} {Y : Matrix κ ι K}
    (hr : (X * Y).rank = Fintype.card κ) :
    Function.Injective (fun M : Matrix κ κ K => X * M * Y) := by
  classical
  have hi : Function.Injective X.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, ← Submodule.finrank_eq_zero]
    have h := X.mulVecLin.finrank_range_add_finrank_ker
    rw [Module.finrank_fintype_fun_eq_card] at h
    have le := Matrix.rank_mul_le_left X Y
    rw [hr, Matrix.rank] at le
    omega
  have hs : Function.Surjective Y.mulVecLin := by
    apply LinearMap.range_eq_top.mp
    apply Submodule.eq_top_of_finrank_eq
    apply (Submodule.finrank_le _).antisymm
    rw [Module.finrank_fintype_fun_eq_card, ← hr]
    exact Matrix.rank_mul_le_right X Y
  intro M M' he
  apply Matrix.toLin'.injective
  apply LinearMap.ext
  intro z
  obtain ⟨x, rfl⟩ := hs z
  apply hi
  have h := congrArg (fun A : Matrix ι ι K => A.mulVecLin x) he
  simp only [Matrix.mulVecLin_mul, LinearMap.comp_apply] at h
  exact h

omit [Fintype κ] in
/-- Entrywise moment identities imply the same identities for all
linear functionals on the matrix space. -/
theorem of_entries {A : ι → Matrix κ κ K}
    (h1 : ∀ a b, ∑ i, A i a b = 0)
    (h2 : ∀ a b c d, ∑ i, A i a b * A i c d = 0) : Vanishing K A := by
  have s1 : ∑ i, A i = 0 := by
    ext a b
    rw [Matrix.sum_apply]
    exact h1 a b
  have s2 (a b : κ) : ∑ i, A i a b • A i = 0 := by
    ext c d
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply]
    exact h2 a b c d
  constructor
  · intro f
    rw [← map_sum, s1, map_zero]
  · intro f g
    have s3 : ∑ i, g (A i) • A i = 0 := by
      ext a b
      have h := congrArg g (s2 a b)
      simp only [map_sum, map_smul, smul_eq_mul, map_zero] at h
      simpa only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply, mul_comm]
        using h
    have h := congrArg f s3
    simpa only [map_sum, map_smul, smul_eq_mul, map_zero, mul_comm] using h

/-- Passage from the square-zero and polarized identities on the leading
matrix to the two vanishing dyad moments. -/
theorem dyad_moments {X : Matrix ι κ K} {Y : Matrix κ ι K} {N : Matrix ι ι K}
    (fac : X * Y = N) (hr : N.rank = Fintype.card κ) (hs : N * N = 0)
    (hp : ∀ a b c d, ∑ i, (N a i * N i b) * (N c i * N i d) = 0) :
    Vanishing K (dyad X Y) := by
  subst N
  let Q : Matrix κ κ K →ₗ[K] Matrix ι ι K := {
    toFun := fun M => X * M * Y
    map_add' := fun M L => by rw [Matrix.mul_add, Matrix.add_mul]
    map_smul' := fun r M => by rw [Matrix.mul_smul, Matrix.smul_mul]; rfl }
  have hi : Function.Injective Q := sandwich_injective hr
  obtain ⟨R, hR⟩ := Q.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  have he (i : ι) : R (Q (dyad X Y i)) = dyad X Y i :=
    LinearMap.congr_fun hR (dyad X Y i)
  have hv : Vanishing K (fun i => Q (dyad X Y i)) := by
    apply of_entries
    · intro a b
      change ∑ i, (X * dyad X Y i * Y) a b = 0
      simp only [two_step]
      rw [← Matrix.mul_apply, hs, Matrix.zero_apply]
    · intro a b c d
      change ∑ i, (X * dyad X Y i * Y) a b * (X * dyad X Y i * Y) c d = 0
      simp only [two_step]
      exact hp a b c d
  constructor
  · intro f
    simpa only [LinearMap.comp_apply, he] using hv.first (f.comp R)
  · intro f g
    simpa only [LinearMap.comp_apply, he] using hv.second (f.comp R) (g.comp R)

/-- The dyad rank in the component bound is the dimension of its matrix
span. The ambient matrix and its factors can have arbitrary finite sizes. -/
theorem leading_component_size [CharZero K]
    {X : Matrix ι κ K} {Y : Matrix κ ι K} {N : Matrix ι ι K}
    (fac : X * Y = N) (hr : N.rank = Fintype.card κ) (hs : N * N = 0)
    (hp : ∀ a b c d, ∑ i, (N a i * N i b) * (N c i * N i d) = 0)
    {s : Finset ι} (hn : s.Nonempty)
    (hsep : Disjoint (Submodule.span K (dyad X Y '' (s : Set ι)))
      (Submodule.span K (dyad X Y '' (s : Set ι)ᶜ))) :
    2 * finrank K (Submodule.span K (dyad X Y '' (s : Set ι))) + 1 ≤ s.card :=
  component_size (dyad_moments fac hr hs hp) hn hsep

/-- Moment interface for a class of middle labels. It suffices that
the first two-step product vanishes elsewhere in its component.
Taking `c = a` and `d = b` gives the sum of squares. -/
theorem middle_moments {X : Matrix ι κ K} {Y : Matrix κ ι K} {N : Matrix ι ι K}
    (fac : X * Y = N) (hr : N.rank = Fintype.card κ) (hs : N * N = 0)
    (hp : ∀ a b c d, ∑ i, (N a i * N i b) * (N c i * N i d) = 0)
    {s t : Finset ι}
    (hsep : Disjoint (Submodule.span K (dyad X Y '' (s : Set ι)))
      (Submodule.span K (dyad X Y '' (s : Set ι)ᶜ)))
    (ht : t ⊆ s) (a b c d : ι) (hz : ∀ i ∈ s, i ∉ t → N a i * N i b = 0) :
    (∑ i ∈ t, N a i * N i b) = 0 ∧
      (∑ i ∈ t, (N a i * N i b) * (N c i * N i d)) = 0 := by
  let F (x y : ι) : Dual K (Matrix κ κ K) := {
    toFun := fun M => (X * M * Y) x y
    map_add' := fun M L => by rw [Matrix.mul_add, Matrix.add_mul, Matrix.add_apply]
    map_smul' := fun r M => by rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply]; rfl }
  have eval (x y i : ι) : F x y (dyad X Y i) = N x i * N i y := by
    rw [← fac]
    exact two_step X Y i x y
  have hzero : ∀ i ∈ s, i ∉ t → F a b (dyad X Y i) = 0 := by
    simpa only [eval] using hz
  simpa only [eval] using
    supported_moments (dyad_moments fac hr hs hp) hsep ht (F a b) (F c d) hzero

end Matrices

end Sic4.PoleMoments

import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases

/-!
The last two-component step at a pole. The ambient index type consists
of active labels. The row-shared component is the complement of `H`.
The reduction works in all characteristics. The cardinality corollary assumes that
characteristic two is excluded.
-/

namespace Sic4.PolePartition

open Matrix

variable {ι 𝕜 : Type} [Field 𝕜] {N : Matrix ι ι 𝕜} {H : Set ι}

/-- The minor formulation of a rank bound on rows `A` and columns `B`. -/
def RankLE (N : Matrix ι ι 𝕜) (A B : Set ι) (n : ℕ) : Prop :=
  ∀ {α : Type} [Fintype α] [DecidableEq α] (r c : α → ι),
    (∀ i, r i ∈ A) → (∀ i, c i ∈ B) → n < Fintype.card α → (N.submatrix r c).det = 0

/-- Ordinary matrix rank supplies the minor formulation, including repeated indices. -/
theorem rankLE_of_rank {A B : Set ι} [Fintype A] [Fintype B] {n : ℕ}
    (h : (N.submatrix (Subtype.val : A → ι) (Subtype.val : B → ι)).rank ≤ n) :
    RankLE N A B n := by
  intro α _ _ r c hr hc hn
  let L := N.submatrix (Subtype.val : A → ι) (Subtype.val : B → ι)
  let r' : α → A := fun i => ⟨r i, hr i⟩
  let c' : α → B := fun i => ⟨c i, hc i⟩
  have h₁ := Matrix.rank_submatrix_le r' (Equiv.refl B) L
  have h₂ := Matrix.rank_submatrix_le c' (Equiv.refl α) (L.submatrix r' (Equiv.refl B))ᵀ
  rw [Matrix.rank_transpose] at h₂
  have h₃ : (N.submatrix r c)ᵀ.rank ≤ n := h₂.trans (h₁.trans h)
  rw [Matrix.rank_transpose] at h₃
  by_contra he
  have hu : IsUnit (N.submatrix r c) := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr he)
  rw [Matrix.rank_of_isUnit _ hu] at h₃
  exact hn.not_ge h₃

/-- Input to the two-component reduction after removing inactive labels. -/
structure Core (N : Matrix ι ι 𝕜) (H : Set ι) : Prop where
  row : ∀ i, ∃ j, N i j ≠ 0
  col : ∀ j, ∃ i, N i j ≠ 0
  oriented : ∀ {i j}, N i j ≠ 0 → N j i = 0
  shared : RankLE N Hᶜ Set.univ 1
  inner : RankLE N H H 2
  outer : RankLE N H Set.univ 3
  cycle : ∃ a b c d, N a b ≠ 0 ∧ N b c ≠ 0 ∧ N c d ≠ 0 ∧ N d a ≠ 0

/-- All two-by-two minors of the indicated rectangle vanish. -/
def Flat (N : Matrix ι ι 𝕜) (A B : Set ι) : Prop :=
  ∀ ⦃i⦄, i ∈ A → ∀ ⦃j⦄, j ∈ A → ∀ ⦃x⦄, x ∈ B → ∀ ⦃y⦄, y ∈ B →
    N i x * N j y = N i y * N j x

/-- Every entry is nonzero and the rectangle has rank one when its sides are nonempty. -/
def Rectangle (N : Matrix ι ι 𝕜) (A B : Set ι) : Prop :=
  Flat N A B ∧ ∀ ⦃i⦄, i ∈ A → ∀ ⦃j⦄, j ∈ B → N i j ≠ 0

def Independent (N : Matrix ι ι 𝕜) (A : Set ι) : Prop :=
  ∀ ⦃i⦄, i ∈ A → ∀ ⦃j⦄, j ∈ A → N i j = 0

/-- All two-step walks from A through D to C pass through B. -/
def Localizes (N : Matrix ι ι 𝕜) (D A B C : Set ι) : Prop :=
  B ⊆ D ∧ ∀ ⦃i⦄, i ∈ A → ∀ ⦃k⦄, k ∈ C → ∀ ⦃j⦄, j ∈ D →
    N i j ≠ 0 → N j k ≠ 0 → j ∈ B

/-- Vertices of H which occur as the middle of an internal two-step walk. -/
def Mid (N : Matrix ι ι 𝕜) (H : Set ι) : Set ι :=
  {j | j ∈ H ∧ (∃ i ∈ H, N i j ≠ 0) ∧ (∃ k ∈ H, N j k ≠ 0)}

def Src (N : Matrix ι ι 𝕜) (H : Set ι) : Set ι :=
  {i | i ∈ H ∧ ∃ j ∈ Mid N H, N i j ≠ 0}

def Tgt (N : Matrix ι ι 𝕜) (H : Set ι) : Set ι :=
  {k | k ∈ H ∧ ∃ j ∈ Mid N H, N j k ≠ 0}

def Back (N : Matrix ι ι 𝕜) (H : Set ι) : Set ι :=
  {l | l ∉ H ∧ ∃ k ∈ Tgt N H, N k l ≠ 0}

namespace Core
variable (h : Core N H)

include h

theorem diag (i : ι) : N i i = 0 := by
  by_contra hn
  exact hn (h.oriented hn)

theorem sharedMinor {i j : ι} (hi : i ∉ H) (hj : j ∉ H) (x y : ι) :
    N i x * N j y = N i y * N j x := by
  have hm := h.shared ![i,j] ![x,y]
    (by intro a; fin_cases a <;> first | exact hi | exact hj)
    (fun _ => Set.mem_univ _) (by simp)
  rw [det_fin_two] at hm
  exact sub_eq_zero.mp hm

theorem sharedArc {i j x : ι} (hi : i ∉ H) (hj : j ∉ H) (hx : N i x ≠ 0) : N j x ≠ 0 := by
  obtain ⟨y, hy⟩ := h.row j
  intro hz
  have ee := h.sharedMinor hi hj x y
  rw [hz, mul_zero] at ee
  exact (mul_ne_zero hx hy) ee

theorem sharedIndependent : Independent N Hᶜ := by
  intro i hi j hj
  by_contra hn
  exact h.sharedArc hi hj hn (h.diag j)

/-- The path minor is triangular. In particular no acyclicity hypothesis is needed. -/
theorem noThree {a b c d : ι} (ha : a ∈ H) (hb : b ∈ H) (hc : c ∈ H) (hd : d ∈ H)
    (hab : N a b ≠ 0) (hbc : N b c ≠ 0) (hcd : N c d ≠ 0) : False := by
  have hm := h.inner ![a,b,c] ![b,c,d]
    (by intro i; fin_cases i <;> first | exact ha | exact hb | exact hc)
    (by intro i; fin_cases i <;> first | exact hb | exact hc | exact hd) (by simp)
  rw [det_fin_three] at hm
  change N a b * N b c * N c d - N a b * N b d * N c c - N a c * N b b * N c d +
      N a c * N b d * N c b + N a d * N b b * N c c - N a d * N b c * N c b = 0 at hm
  rw [h.diag b, h.diag c, h.oriented hbc] at hm
  simp only [mul_zero, zero_mul, sub_zero, add_zero] at hm
  exact (mul_ne_zero (mul_ne_zero hab hbc) hcd) hm


private theorem midOfOutside {a b c d : ι} (ha : a ∉ H) (hab : N a b ≠ 0)
    (hbc : N b c ≠ 0) (hcd : N c d ≠ 0) (hda : N d a ≠ 0) : (Mid N H).Nonempty := by
  have hb : b ∈ H := by
    by_contra hb
    exact hab (h.sharedIndependent ha hb)
  have hc : c ∈ H := by
    by_contra hc
    exact h.sharedArc ha hc hab (h.oriented hbc)
  have hd : d ∈ H := by
    by_contra hd
    exact hda (h.sharedIndependent hd ha)
  exact ⟨c, hc, ⟨b, hb, hbc⟩, d, hd, hcd⟩

theorem midNonempty : (Mid N H).Nonempty := by
  obtain ⟨a, b, c, d, hab, hbc, hcd, hda⟩ := h.cycle
  by_cases ha : a ∈ H
  · by_cases hb : b ∈ H
    · by_cases hc : c ∈ H
      · by_cases hd : d ∈ H
        · exact (h.noThree ha hb hc hd hab hbc hcd).elim
        · exact h.midOfOutside hd hda hab hbc hcd
      · exact h.midOfOutside hc hcd hda hab hbc
    · exact h.midOfOutside hb hbc hcd hda hab
  · exact h.midOfOutside ha hab hbc hcd hda

theorem intoSrc {x s : ι} (hx : x ∈ H) (hs : s ∈ Src N H) : N x s = 0 := by
  obtain ⟨hs, m, hm, hsm⟩ := hs
  obtain ⟨t, ht, hmt⟩ := hm.2.2
  by_contra he
  exact h.noThree hx hs hm.1 ht he hsm hmt

theorem fromTgt {t y : ι} (ht : t ∈ Tgt N H) (hy : y ∈ H) : N t y = 0 := by
  obtain ⟨ht, m, hm, hmt⟩ := ht
  obtain ⟨s, hs, hsm⟩ := hm.2.1
  by_contra he
  exact h.noThree hs hm.1 ht hy hsm hmt he

theorem midIndependent : Independent N (Mid N H) := by
  intro i hi j hj
  obtain ⟨s, hs, hsi⟩ := hi.2.1
  obtain ⟨t, ht, hjt⟩ := hj.2.2
  by_contra hij
  exact h.noThree hs hi.1 hj.1 ht hsi hij hjt

theorem srcNonempty : (Src N H).Nonempty := by
  obtain ⟨m, hm⟩ := h.midNonempty
  obtain ⟨s, hs, he⟩ := hm.2.1
  exact ⟨s, hs, m, hm, he⟩

theorem tgtNonempty : (Tgt N H).Nonempty := by
  obtain ⟨m, hm⟩ := h.midNonempty
  obtain ⟨t, ht, he⟩ := hm.2.2
  exact ⟨t, ht, m, hm, he⟩

theorem tgtExit {t : ι} (ht : t ∈ Tgt N H) : ∃ k ∈ Back N H, N t k ≠ 0 := by
  obtain ⟨k, hk⟩ := h.row t
  exact ⟨k, ⟨fun h₀ => hk (h.fromTgt ht h₀), t, ht, hk⟩, hk⟩

theorem backNonempty : (Back N H).Nonempty := by
  obtain ⟨t, ht⟩ := h.tgtNonempty
  obtain ⟨k, hk, _⟩ := h.tgtExit ht
  exact ⟨k, hk⟩

theorem backSrc : Rectangle N (Back N H) (Src N H) := by
  refine ⟨fun _ hi _ hj x _ y _ => h.sharedMinor hi.1 hj.1 x y, ?_⟩
  intro i hi s hs
  obtain ⟨j, hj⟩ := h.col s
  exact h.sharedArc (fun h₀ => hj (h.intoSrc h₀ hs)) hi.1 hj

theorem srcMidFlat : Flat N (Src N H) (Mid N H) := by
  intro i hi j hj x hx y hy
  obtain ⟨t, ht, he⟩ := hx.2.2
  have hm := h.inner ![i,j,x] ![x,y,t]
    (by intro a; fin_cases a <;> first | exact hi.1 | exact hj.1 | exact hx.1)
    (by intro a; fin_cases a <;> first | exact hx.1 | exact hy.1 | exact ht) (by simp)
  rw [det_fin_three] at hm
  change N i x * N j y * N x t - N i x * N j t * N x y - N i y * N j x * N x t +
      N i y * N j t * N x x + N i t * N j x * N x y - N i t * N j y * N x x = 0 at hm
  rw [h.diag x, h.midIndependent hx hy] at hm
  simp only [mul_zero, sub_zero, add_zero] at hm
  exact mul_right_cancel₀ he (sub_eq_zero.mp hm)

theorem midTgtFlat : Flat N (Mid N H) (Tgt N H) := by
  intro i hi j hj x hx y hy
  obtain ⟨s, hs, he⟩ := hi.2.1
  have hm := h.inner ![s,i,j] ![i,x,y]
    (by intro a; fin_cases a <;> first | exact hs | exact hi.1 | exact hj.1)
    (by intro a; fin_cases a <;> first | exact hi.1 | exact hx.1 | exact hy.1) (by simp)
  rw [det_fin_three] at hm
  change N s i * N i x * N j y - N s i * N i y * N j x - N s x * N i i * N j y +
      N s x * N i y * N j i + N s y * N i i * N j x - N s y * N i x * N j i = 0 at hm
  rw [h.diag i, h.midIndependent hj hi] at hm
  simp only [mul_zero, zero_mul, sub_zero, add_zero, mul_assoc] at hm
  exact mul_left_cancel₀ he (sub_eq_zero.mp hm)

omit h in
private theorem full_of_covers {A B : Set ι} (hf : Flat N A B)
    (hr : ∀ i ∈ A, ∃ y ∈ B, N i y ≠ 0) (hc : ∀ x ∈ B, ∃ j ∈ A, N j x ≠ 0) :
    Rectangle N A B := by
  refine ⟨hf, ?_⟩
  intro i hi x hx hz
  obtain ⟨y, hy, hiy⟩ := hr i hi
  obtain ⟨j, hj, hjx⟩ := hc x hx
  have he := hf hi hj hx hy
  rw [hz, zero_mul] at he
  exact (mul_ne_zero hiy hjx) he.symm

theorem srcMid : Rectangle N (Src N H) (Mid N H) := by
  apply full_of_covers h.srcMidFlat (fun _ hi => hi.2)
  intro x hx
  obtain ⟨i, hi, he⟩ := hx.2.1
  exact ⟨i, ⟨hi, x, hx, he⟩, he⟩

theorem midTgt : Rectangle N (Mid N H) (Tgt N H) := by
  refine full_of_covers h.midTgtFlat ?_ (fun _ hx => hx.2)
  intro i hi
  obtain ⟨x, hx, he⟩ := hi.2.2
  exact ⟨x, ⟨hx, i, hi, he⟩, he⟩


/-- A nonzero internal path consumes two pivot rows. The rank-three bound on
all H rows then forces any two terminal rows to be proportional globally. -/
theorem tgtFlat : Flat N (Tgt N H) Set.univ := by
  intro i hi j hj x _ y _
  obtain ⟨m, hm⟩ := h.midNonempty
  obtain ⟨s, hs, hsm⟩ := hm.2.1
  obtain ⟨t, ht, hmt⟩ := hm.2.2
  let r : Fin 2 → ι := ![s,m]
  let c : Fin 2 → ι := ![m,t]
  let u : Fin 2 → ι := ![i,j]
  let v : Fin 2 → ι := ![x,y]
  have hu : ∀ a, u a ∈ Tgt N H := by
    intro a
    fin_cases a
    · exact hi
    · exact hj
  have hc : ∀ a, c a ∈ H := by
    intro a
    fin_cases a
    · exact hm.1
    · exact ht
  have hr : ∀ a, r a ∈ H := by
    intro a
    fin_cases a
    · exact hs
    · exact hm.1
  have hz := h.outer (Sum.elim r u) (Sum.elim c v)
    (by rintro (a | a); exact hr a; exact (hu a).1)
    (fun _ => Set.mem_univ _) (by simp)
  have he : N.submatrix (Sum.elim r u) (Sum.elim c v) =
      Matrix.fromBlocks (N.submatrix r c) (N.submatrix r v) 0 (N.submatrix u v) := by
    ext a b
    cases a with
    | inl a => cases b <;> rfl
    | inr a =>
      cases b with
      | inl b => exact h.fromTgt (hu a) (hc b)
      | inr b => rfl
  rw [he, Matrix.det_fromBlocks_zero₂₁, det_fin_two, det_fin_two] at hz
  change (N s m * N m t - N s t * N m m) * (N i x * N j y - N i y * N j x) = 0 at hz
  rw [h.diag m, mul_zero, sub_zero] at hz
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (mul_ne_zero hsm hmt))

theorem tgtBack : Rectangle N (Tgt N H) (Back N H) := by
  apply full_of_covers
  · exact fun _ hi _ hj _ _ _ _ => h.tgtFlat hi hj (Set.mem_univ _) (Set.mem_univ _)
  · exact fun _ ht => h.tgtExit ht
  · exact fun _ hk => hk.2

omit h in
theorem srcLocalizes : Localizes N H (Back N H) (Src N H) (Mid N H) :=
  ⟨fun _ hi => hi.1, fun _ _ _ hk _ hj _ he => ⟨hj, _, hk, he⟩⟩

omit h in
theorem midLocalizes : Localizes N H (Src N H) (Mid N H) (Tgt N H) :=
  ⟨fun _ hi => hi.1, fun _ hi _ hk _ hj e f => ⟨hj, ⟨_, hi.1, e⟩, _, hk.1, f⟩⟩

omit h in
theorem tgtLocalizes : Localizes N H (Mid N H) (Tgt N H) (Back N H) :=
  ⟨fun _ hi => hi.1, fun _ hi _ _ _ hj e _ => ⟨hj, _, hi, e⟩⟩

omit h in
theorem backLocalizes : Localizes N Hᶜ (Tgt N H) (Back N H) (Src N H) :=
  ⟨fun _ hi => hi.1, fun _ hi _ _ _ hj e _ => ⟨hj, _, hi, e⟩⟩

/-- All four rectangles on the common choice of vertex classes. -/
theorem fourRectangles :
    (Back N H).Nonempty ∧ (Src N H).Nonempty ∧ (Mid N H).Nonempty ∧ (Tgt N H).Nonempty ∧
    Independent N (Back N H) ∧ Independent N (Src N H) ∧
    Independent N (Mid N H) ∧ Independent N (Tgt N H) ∧
    Rectangle N (Back N H) (Src N H) ∧ Rectangle N (Src N H) (Mid N H) ∧
    Rectangle N (Mid N H) (Tgt N H) ∧ Rectangle N (Tgt N H) (Back N H) :=
  ⟨h.backNonempty, h.srcNonempty, h.midNonempty, h.tgtNonempty,
    fun _ hi _ hj => h.sharedIndependent hi.1 hj.1, fun _ hi _ hj => h.intoSrc hi.1 hj,
    h.midIndependent, fun _ hi _ hj => h.fromTgt hi hj.1, h.backSrc, h.srcMid, h.midTgt, h.tgtBack⟩

theorem disjointClasses :
    Disjoint (Back N H) (Src N H) ∧ Disjoint (Back N H) (Mid N H) ∧
    Disjoint (Back N H) (Tgt N H) ∧ Disjoint (Src N H) (Mid N H) ∧
    Disjoint (Src N H) (Tgt N H) ∧ Disjoint (Mid N H) (Tgt N H) := by
  refine ⟨Set.disjoint_left.mpr (fun _ hi hj => hi.1 hj.1),
    Set.disjoint_left.mpr (fun _ hi hj => hi.1 hj.1),
    Set.disjoint_left.mpr (fun _ hi hj => hi.1 hj.1),
    Set.disjoint_left.mpr (fun i hi hj => h.srcMid.2 hi hj (h.diag i)),
    Set.disjoint_left.mpr ?_, Set.disjoint_left.mpr (fun i hi hj => h.midTgt.2 hi hj (h.diag i))⟩
  intro i hi hj
  obtain ⟨m, hm, he⟩ := hi.2
  exact he (h.fromTgt hj hm.1)

end Core

open scoped Classical
variable [Fintype ι]

/-- Linear and polarized quadratic dyad tests with arbitrary outer labels. -/
def Moments (N : Matrix ι ι 𝕜) (D : Set ι) : Prop :=
  (∀ i k, (∑ j ∈ D.toFinset, N i j * N j k) = 0) ∧
  ∀ i k r t, (∑ j ∈ D.toFinset, N i j * N j k * (N r j * N j t)) = 0

/-- Two local moments for a walk through the middle class B. -/
def LocalMoments (N : Matrix ι ι 𝕜) (A B C : Set ι) : Prop :=
  ∀ ⦃i⦄, i ∈ A → ∀ ⦃k⦄, k ∈ C →
    (∑ j ∈ B.toFinset, N i j * N j k) = 0 ∧
    (∑ j ∈ B.toFinset, (N i j * N j k) ^ 2) = 0

variable {A B C D : Set ι}

/-- The support argument keeps arbitrary weights, including a second outer test. -/
theorem Localizes.restrict (h : Localizes N D A B C) {i k : ι} (hi : i ∈ A) (hk : k ∈ C)
    (w : ι → 𝕜) :
    (∑ j ∈ B.toFinset, N i j * N j k * w j) =
    ∑ j ∈ D.toFinset, N i j * N j k * w j := by
  apply Finset.sum_subset
  · intro j hj
    exact Set.mem_toFinset.mpr (h.1 (Set.mem_toFinset.mp hj))
  · intro j hj hnot
    by_cases h₁ : N i j = 0
    · rw [h₁, zero_mul, zero_mul]
    by_cases h₂ : N j k = 0
    · rw [h₂, mul_zero, zero_mul]
    exact (hnot (Set.mem_toFinset.mpr (h.2 hi hk (Set.mem_toFinset.mp hj) h₁ h₂))).elim

theorem Localizes.transfer (h : Localizes N D A B C) (m : Moments N D) :
    LocalMoments N A B C := by
  intro i hi k hk
  constructor
  · have eq := h.restrict hi hk (fun _ => 1)
    simpa only [mul_one, m.1] using eq
  · simp only [pow_two]
    exact (h.restrict hi hk (fun j => N i j * N j k)).trans (m.2 i k i k)

/-- Interface for the four-class obstruction at a pole. It imposes no conditions
on unused labels or on rectangles between opposite classes. -/
structure FourBlocks (N : Matrix ι ι 𝕜) (A B C D : Set ι) : Prop where
  occupied : A.Nonempty ∧ B.Nonempty ∧ C.Nonempty ∧ D.Nonempty
  separate : Disjoint A B ∧ Disjoint A C ∧ Disjoint A D ∧
      Disjoint B C ∧ Disjoint B D ∧ Disjoint C D
  independent : Independent N A ∧ Independent N B ∧ Independent N C ∧ Independent N D
  consecutive : Rectangle N A B ∧ Rectangle N B C ∧ Rectangle N C D ∧ Rectangle N D A
  moments : LocalMoments N A B C ∧ LocalMoments N B C D ∧
      LocalMoments N C D A ∧ LocalMoments N D A B

/-- The two-component reduction, including all four localized moments.
Only the two components need satisfy the original tensor tests. -/
theorem twoComponentReduction (h : Core N H) (hH : Moments N H) (hK : Moments N Hᶜ) :
    FourBlocks N (Back N H) (Src N H) (Mid N H) (Tgt N H) := by
  obtain ⟨hb, hs, hm, ht, ib, isrc, im, it, rectangles⟩ := h.fourRectangles
  exact ⟨⟨hb, hs, hm, ht⟩, h.disjointClasses, ⟨ib, isrc, im, it⟩, rectangles,
    Core.srcLocalizes.transfer hH, Core.midLocalizes.transfer hH,
    Core.tgtLocalizes.transfer hH, Core.backLocalizes.transfer hK⟩


theorem rowRankLE_of_rank {n : ℕ}
    (h : (N.submatrix (Subtype.val : A → ι) id).rank ≤ n) :
    RankLE N A Set.univ n := by
  apply rankLE_of_rank
  let L := N.submatrix (Subtype.val : A → ι) id
  have hh := Matrix.rank_submatrix_le
    (Subtype.val : ↥(Set.univ : Set ι) → ι) (Equiv.refl A) Lᵀ
  rw [Matrix.rank_transpose] at hh
  rw [← Matrix.rank_transpose]
  exact hh.trans h

/-- Direct matrix-rank version of the reduction for a finite set of active labels. -/
theorem fourBlocks_of_rank
    (row : ∀ i, ∃ j, N i j ≠ 0) (col : ∀ j, ∃ i, N i j ≠ 0)
    (oriented : ∀ ⦃i j⦄, N i j ≠ 0 → N j i = 0)
    (shared : (N.submatrix (Subtype.val : ↥(Hᶜ : Set ι) → ι) id).rank ≤ 1)
    (inner : (N.submatrix (Subtype.val : H → ι) (Subtype.val : H → ι)).rank ≤ 2)
    (outer : (N.submatrix (Subtype.val : H → ι) id).rank ≤ 3)
    (cycle : ∃ a b c d, N a b ≠ 0 ∧ N b c ≠ 0 ∧ N c d ≠ 0 ∧ N d a ≠ 0)
    (hH : Moments N H) (hK : Moments N Hᶜ) :
    FourBlocks N (Back N H) (Src N H) (Mid N H) (Tgt N H) :=
  twoComponentReduction ⟨row, col, fun h => oriented h, rowRankLE_of_rank shared, rankLE_of_rank inner,
    rowRankLE_of_rank outer, cycle⟩ hH hK

/-- Over a field of characteristic different from two, two nonzero contributions
cannot cancel simultaneously in the first two moments. -/
theorem LocalMoments.middle_card [NeZero (2 : 𝕜)]
    (hm : LocalMoments N A B C) (ab : Rectangle N A B) (bc : Rectangle N B C)
    (ha : A.Nonempty) (hb : B.Nonempty) (hc : C.Nonempty) : 3 ≤ B.toFinset.card := by
  obtain ⟨i, hi⟩ := ha
  obtain ⟨j, hj⟩ := hb
  obtain ⟨k, hk⟩ := hc
  have pos := Finset.card_pos.mpr (show B.toFinset.Nonempty from ⟨j, Set.mem_toFinset.mpr hj⟩)
  have hn (x : ι) (hx : x ∈ B) : N i x * N x k ≠ 0 :=
    mul_ne_zero (ab.2 hi hx) (bc.2 hx hk)
  obtain ⟨h₁, h₂⟩ := hm hi hk
  by_contra ht
  have hsmall : B.toFinset.card = 1 ∨ B.toFinset.card = 2 := by omega
  rcases hsmall with hone | htwo
  · obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hone
    rw [hx, Finset.sum_singleton] at h₁
    exact hn x (Set.mem_toFinset.mp (by rw [hx]; exact Finset.mem_singleton_self x)) h₁
  obtain ⟨x, y, hxy, hs⟩ := Finset.card_eq_two.mp htwo
  have hy : y ∈ B := Set.mem_toFinset.mp (by rw [hs]; simp)
  have hx : x ∉ ({y} : Finset ι) := by simpa using hxy
  rw [hs, Finset.sum_insert hx, Finset.sum_singleton] at h₁ h₂
  rw [eq_neg_of_add_eq_zero_left h₁, neg_sq, ← two_mul] at h₂
  exact mul_ne_zero (NeZero.ne (2 : 𝕜)) (pow_ne_zero _ (hn y hy)) h₂

theorem FourBlocks.card_bounds [NeZero (2 : 𝕜)] (h : FourBlocks N A B C D) :
    3 ≤ A.toFinset.card ∧ 3 ≤ B.toFinset.card ∧ 3 ≤ C.toFinset.card ∧ 3 ≤ D.toFinset.card := by
  obtain ⟨a, b, c, d⟩ := h.occupied
  obtain ⟨ab, bc, cd, da⟩ := h.consecutive
  obtain ⟨u, v, w, x⟩ := h.moments
  exact ⟨x.middle_card da ab d a b, u.middle_card ab bc a b c,
    v.middle_card bc cd b c d, w.middle_card cd da c d a⟩

end Sic4.PolePartition

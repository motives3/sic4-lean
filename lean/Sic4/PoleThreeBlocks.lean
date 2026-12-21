import Sic4.PoleActive
import Sic4.PolePartition

/-!
The rank-three branch of the strict leading matrix. The three shifted
rectangles are full and have rank one. Both moment identities restrict
to each class, including the polarized second moment.
-/

namespace Sic4.PolePartition

open Matrix
open scoped Classical

variable {ι 𝕜 : Type} [Field 𝕜] {N : Matrix ι ι 𝕜} {A B C : Set ι}

/-- The out-neighbour set of every vertex of A is exactly B. -/
def Successor (N : Matrix ι ι 𝕜) (A B : Set ι) : Prop :=
  ∀ ⦃i⦄, i ∈ A → ∀ j, N i j ≠ 0 ↔ j ∈ B

theorem Successor.independent (ab : Successor N A B) (sep : Disjoint A B) :
    Independent N A := by
  intro i hi j hj
  by_contra he
  exact Set.disjoint_left.mp sep hj ((ab hi j).mp he)

theorem Successor.localizes (ab : Successor N A B) : Localizes N Set.univ A B C := by
  exact ⟨Set.subset_univ _, fun _ hi _ _ j _ he _ => (ab hi j).mp he⟩

/-- A full rectangle with vanishing two-by-two minors has an explicit
nonzero rank-one factorization. -/
theorem Rectangle.factorization (ab : Rectangle N A B) (a : A.Nonempty) (b : B.Nonempty) :
    ∃ (u : A → 𝕜) (v : B → 𝕜), (∀ i, u i ≠ 0) ∧ (∀ j, v j ≠ 0) ∧
      N.submatrix (Subtype.val : A → ι) (Subtype.val : B → ι) = vecMulVec u v := by
  obtain ⟨x,hx⟩ := a
  obtain ⟨y,hy⟩ := b
  refine ⟨fun i => N i y / N x y, fun j => N x j,
    fun i => div_ne_zero (ab.2 i.property hy) (ab.2 hx hy),
    fun j => ab.2 hx j.property, ?_⟩
  ext i j
  change N i j = N i y / N x y * N x j
  rw [div_mul_eq_mul_div, eq_div_iff (ab.2 hx hy)]
  exact ab.1 i.property hx j.property hy

theorem Rectangle.rank_one [Fintype A] [Fintype B] (ab : Rectangle N A B)
    (a : A.Nonempty) (b : B.Nonempty) :
    (N.submatrix (Subtype.val : A → ι) (Subtype.val : B → ι)).rank = 1 := by
  obtain ⟨u,v,_,_,fac⟩ := ab.factorization a b
  apply le_antisymm
  · rw [fac]
    exact rank_vecMulVec_le u v
  by_contra! h
  have sm : RankLE N A B 0 := rankLE_of_rank (Nat.le_of_lt_succ h)
  obtain ⟨x,hx⟩ := a
  obtain ⟨y,hy⟩ := b
  have hz := sm (fun _ : Fin 1 => x) (fun _ => y) (fun _ => hx) (fun _ => hy) (by simp)
  rw [det_fin_one] at hz
  exact ab.2 hx hy hz

variable [Fintype ι]

/-- The extra two pivots come from the other two cycle rectangles.
An arbitrary minor of A to B is the remaining determinant factor. -/
theorem Successor.rectangle (ab : Successor N A B) (bc : Successor N B C)
    (ca : Successor N C A) (sep : Disjoint A B) (sep' : Disjoint B C)
    (sep'' : Disjoint C A) (b : B.Nonempty) (c : C.Nonempty) (rk : N.rank ≤ 3) : Rectangle N A B := by
  refine ⟨?_, fun _ hi j hj => (ab hi j).mpr hj⟩
  intro i hi j hj x hx y hy
  obtain ⟨s,hs⟩ := b
  obtain ⟨t,ht⟩ := c
  let r : Fin 2 → ι := ![i,j]
  let q : Fin 2 → ι := ![x,y]
  let u : Fin 2 → ι := ![s,t]
  let v : Fin 2 → ι := ![t,i]
  have hq (k) : q k ∈ B := by
    fin_cases k
    · exact hx
    · exact hy
  have hz (k l) : N (u k) (q l) = 0 := by
    by_contra he
    fin_cases k
    · exact Set.disjoint_left.mp sep' (hq l) ((bc hs _).mp he)
    · exact Set.disjoint_left.mp sep ((ca ht _).mp he) (hq l)
  have he : N.submatrix (Sum.elim r u) (Sum.elim q v) =
      Matrix.fromBlocks (N.submatrix r q) (N.submatrix r v) 0 (N.submatrix u v) := by
    ext a b
    cases a with
    | inl a => cases b <;> rfl
    | inr a =>
      cases b with
      | inl b => exact hz a b
      | inr b => rfl
  have small : RankLE N Set.univ Set.univ 3 := by
    apply rowRankLE_of_rank
    exact (Matrix.rank_submatrix_le _ (Equiv.refl ι) N).trans rk
  have hm := small (Sum.elim r u) (Sum.elim q v)
    (fun _ => Set.mem_univ _) (fun _ => Set.mem_univ _) (by simp)
  rw [he, Matrix.det_fromBlocks_zero₂₁, det_fin_two, det_fin_two] at hm
  change (N i x * N j y - N i y * N j x) * (N s t * N t i - N s i * N t t) = 0 at hm
  have st : N s t ≠ 0 := (bc hs _).mpr ht
  have ti : N t i ≠ 0 := (ca ht _).mpr hi
  have tt := ca.independent sep'' ht ht
  rw [tt, mul_zero, sub_zero] at hm
  exact sub_eq_zero.mp ((mul_eq_zero.mp hm).resolve_right (mul_ne_zero st ti))


/-- For an arbitrary pair of outer labels all nonzero intermediates through
a fixed successor class occur together, or there are none. -/
theorem Successor.moments (ab : Successor N A B) (bc : Successor N B C)
    (ca : Successor N C A) (sep : Disjoint A B) (sep' : Disjoint B C)
    (cover : ∀ i, i ∈ A ∨ i ∈ B ∨ i ∈ C) (m : Moments N Set.univ) : Moments N B := by
  have restrict (i k : ι) (w : ι → 𝕜)
      (zero : (∑ j, N i j * N j k * w j) = 0) :
      (∑ j ∈ B.toFinset, N i j * N j k * w j) = 0 := by
    rcases cover i with hi | hi | hi
    · have h : Localizes N Set.univ A B Set.univ := ab.localizes
      simpa only [Set.toFinset_univ] using (h.restrict hi (Set.mem_univ k) w).trans
        (by simpa only [Set.toFinset_univ] using zero)
    · apply Finset.sum_eq_zero
      intro j hj
      rw [bc.independent sep' hi (Set.mem_toFinset.mp hj), zero_mul, zero_mul]
    · apply Finset.sum_eq_zero
      intro j hj
      have hz : N i j = 0 := by
        by_contra e
        exact Set.disjoint_left.mp sep ((ca hi j).mp e) (Set.mem_toFinset.mp hj)
      rw [hz, zero_mul, zero_mul]
  constructor
  · intro i k
    simpa only [mul_one] using restrict i k (fun _ => 1) (by simpa only [mul_one, Set.toFinset_univ] using m.1 i k)
  · intro i k u v
    exact restrict i k (fun j => N u j * N j v) (by simpa only [Set.toFinset_univ] using m.2 i k u v)

theorem moments_of_matrix
    (nil : N * N = 0)
    (pol : ∀ i k r t, ∑ j, (N i j * N j k) * (N r j * N j t) = 0) :
    Moments N Set.univ := by
  constructor
  · intro i k
    have hh := congrArg (fun T => T i k) nil
    simpa only [Matrix.mul_apply, Matrix.zero_apply, Set.toFinset_univ] using hh
  · intro i k r t
    simpa only [Set.toFinset_univ] using pol i k r t

/-- All conclusions on the same three classes, including localized
polarizations with no restrictions on the outer pair. -/
structure ThreeBlocks (N : Matrix ι ι 𝕜) (A B C : Set ι) : Prop where
  occupied : A.Nonempty ∧ B.Nonempty ∧ C.Nonempty
  separate : Disjoint A B ∧ Disjoint A C ∧ Disjoint B C
  cover : ∀ i, i ∈ A ∨ i ∈ B ∨ i ∈ C
  support : ∀ i j, N i j ≠ 0 ↔
    (i ∈ A ∧ j ∈ B) ∨ (i ∈ B ∧ j ∈ C) ∨ (i ∈ C ∧ j ∈ A)
  independent : Independent N A ∧ Independent N B ∧ Independent N C
  consecutive : Rectangle N A B ∧ Rectangle N B C ∧ Rectangle N C A
  moments : LocalMoments N A B C ∧ LocalMoments N B C A ∧ LocalMoments N C A B
  polarized : Moments N A ∧ Moments N B ∧ Moments N C

theorem ThreeBlocks.card_bounds [NeZero (2 : 𝕜)] (h : ThreeBlocks N A B C) :
    3 ≤ A.toFinset.card ∧ 3 ≤ B.toFinset.card ∧ 3 ≤ C.toFinset.card := by
  obtain ⟨a,b,c⟩ := h.occupied
  obtain ⟨ab,bc,ca⟩ := h.consecutive
  obtain ⟨u,v,w⟩ := h.moments
  exact ⟨w.middle_card ca ab c a b, u.middle_card ab bc a b c, v.middle_card bc ca b c a⟩

theorem ThreeBlocks.ranks (h : ThreeBlocks N A B C) :
    (N.submatrix (Subtype.val : A → ι) (Subtype.val : B → ι)).rank = 1 ∧
    (N.submatrix (Subtype.val : B → ι) (Subtype.val : C → ι)).rank = 1 ∧
    (N.submatrix (Subtype.val : C → ι) (Subtype.val : A → ι)).rank = 1 := by
  obtain ⟨a,b,c⟩ := h.occupied
  obtain ⟨ab,bc,ca⟩ := h.consecutive
  exact ⟨ab.rank_one a b, bc.rank_one b c, ca.rank_one c a⟩

/-- A rank bound of three and the two tensor tests suffice on active labels. -/
theorem threeBlocks_of_rank [Nonempty ι]
    (oriented : ∀ ⦃i j⦄, N i j ≠ 0 → N j i = 0) (rk : N.rank ≤ 3)
    (row : ∀ i, ∃ j, N i j ≠ 0) (col : ∀ j, ∃ i, N i j ≠ 0)
    (m : Moments N Set.univ) : ∃ A B C, ThreeBlocks N A B C := by
  obtain ⟨A,B,C,a,b,c,dab,dac,dbc,cover,supp⟩ :=
    PoleCycles.rank_three_partition oriented rk row col
  have ab : Successor N A B := by
    intro i hi j
    rw [supp]
    simp only [hi, Set.disjoint_left.mp dab hi, Set.disjoint_left.mp dac hi,
      true_and, false_and, or_false]
  have bc : Successor N B C := by
    intro i hi j
    rw [supp]
    simp only [hi, Set.disjoint_left.mp dab.symm hi, Set.disjoint_left.mp dbc hi,
      true_and, false_and, or_false, false_or]
  have ca : Successor N C A := by
    intro i hi j
    rw [supp]
    simp only [hi, Set.disjoint_left.mp dac.symm hi, Set.disjoint_left.mp dbc.symm hi,
      true_and, false_and, false_or]
  have cab (i) : i ∈ C ∨ i ∈ A ∨ i ∈ B := (cover i).elim (fun ha => .inr (.inl ha))
    (fun h => h.elim (fun hb => .inr (.inr hb)) Or.inl)
  have bca (i) : i ∈ B ∨ i ∈ C ∨ i ∈ A := (cover i).elim (fun ha => .inr (.inr ha))
    (fun h => h.elim Or.inl (fun hc => .inr (.inl hc)))
  exact ⟨A,B,C,⟨a,b,c⟩,⟨dab,dac,dbc⟩,cover,supp,
    ⟨ab.independent dab,bc.independent dbc,ca.independent dac.symm⟩,
    ⟨ab.rectangle bc ca dab dbc dac.symm b c rk, bc.rectangle ca ab dbc dac.symm dab c a rk,
      ca.rectangle ab bc dac.symm dab dbc a b rk⟩,
    ⟨ab.localizes.transfer m,bc.localizes.transfer m,ca.localizes.transfer m⟩,
    ⟨ca.moments ab bc dac.symm dab cab m,ab.moments bc ca dab dbc cover m,
      bc.moments ca ab dbc dac.symm bca m⟩⟩

end Sic4.PolePartition


namespace Sic4.SIC
open PoleReduction PoleCycles PoleScale PolePartition
open scoped Classical

variable {K : Type} [Field K] {V : ValuationSubring K} {R : Reciprocal K (1/5)}
    {A : Gauge R V} {ρ : LogGroup V}

/-- In the low-rank branch the actual active residue matrix has three
full rank-one rectangles. Every class has at least three labels. -/
theorem StrictLeading.rank_three_blocks (hs : StrictLeading A ρ)
    (c : Ground V) (rk : (coreMatrix A).rank ≤ 3) :
    ∃ U W Z : Set (activeRows A), ThreeBlocks (coreMatrix A) U W Z ∧
      3 ≤ U.toFinset.card ∧ 3 ≤ W.toFinset.card ∧ 3 ≤ Z.toFinset.card := by
  obtain ⟨⟨i,hi⟩,row,col,ori,nil,pol,_,_⟩ := hs.active_core c
  letI : Nonempty (activeRows A) := ⟨⟨i,hi⟩⟩
  letI := c.two
  letI := c.five
  obtain ⟨U,W,Z,h⟩ := threeBlocks_of_rank ori rk row col (moments_of_matrix nil pol)
  exact ⟨U,W,Z,h,h.card_bounds⟩

/-- A rank-four alternative with all conclusions on the same classes. -/
theorem StrictLeading.block_alternative (hs : StrictLeading A ρ) (c : Ground V) :
    (coreMatrix A).rank = 4 ∨ ((coreMatrix A).rank = 3 ∧
      ∃ U W Z : Set (activeRows A), ThreeBlocks (coreMatrix A) U W Z ∧
        3 ≤ U.toFinset.card ∧ 3 ≤ W.toFinset.card ∧ 3 ≤ Z.toFinset.card) := by
  obtain ⟨_,_,_,_,_,_,lo,hi⟩ := hs.active_core c
  by_cases h : (coreMatrix A).rank = 4
  · exact .inl h
  have hr : (coreMatrix A).rank = 3 := by omega
  exact .inr ⟨hr,hs.rank_three_blocks c hr.le⟩

end Sic4.SIC

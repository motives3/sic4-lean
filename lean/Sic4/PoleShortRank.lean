import Sic4.PoleCycles

/-! Rank bounds from short directed cycles in the support of a matrix. -/

namespace Sic4.PoleCycles
open Matrix Finset

variable {ι 𝕜 : Type} [Fintype ι] [Field 𝕜] {N : Matrix ι ι 𝕜}

private theorem lower {n : ℕ} (r c : Fin n → ι) (tr : (N.submatrix r c).BlockTriangular id)
    (diag : ∀ i, N (r i) (c i) ≠ 0) : n ≤ N.rank := by
  have h₁ := Matrix.rank_submatrix_le r (Equiv.refl ι) N
  have h₂ := Matrix.rank_submatrix_le c (Equiv.refl (Fin n)) (N.submatrix r (Equiv.refl ι))ᵀ
  rw [Matrix.rank_transpose] at h₂
  have h₃ : (N.submatrix r c)ᵀ.rank ≤ N.rank := h₂.trans h₁
  rw [Matrix.rank_transpose] at h₃
  have hd : (N.submatrix r c).det ≠ 0 := by
    rw [Matrix.det_of_upperTriangular tr]
    exact Finset.prod_ne_zero_iff.mpr (fun i _ => diag i)
  have hu := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hd)
  rwa [Matrix.rank_of_isUnit _ hu, Fintype.card_fin] at h₃

private theorem fourPivot {a b c d e f g h : ι}
    (p : N a e ≠ 0) (q : N b f ≠ 0) (r : N c g ≠ 0) (s : N d h ≠ 0)
    (be : N b e = 0) (ce : N c e = 0) (cf : N c f = 0)
    (de : N d e = 0) (df : N d f = 0) (dg : N d g = 0) : 4 ≤ N.rank := by
  apply lower ![a,b,c,d] ![e,f,g,h]
  · intro i j hij
    fin_cases i <;> fin_cases j <;> first
      | exact False.elim (not_lt_of_ge (by decide) hij)
      | exact be
      | exact ce
      | exact cf
      | exact de
      | exact df
      | exact dg
  · intro i
    fin_cases i <;> first | exact p | exact q | exact r | exact s

variable (oriented : ∀ ⦃i j⦄, N i j ≠ 0 → N j i = 0)
include oriented

omit [Fintype ι] in
private theorem diag (i : ι) : N i i = 0 := by
  by_contra hn
  exact hn (oriented hn)

theorem triangle_rank (h : Triangle N) : 3 ≤ N.rank := by
  obtain ⟨a,b,c,ab,bc,ca⟩ := h
  apply lower ![a,b,c] ![b,c,a]
  · intro i j hij
    fin_cases i <;> fin_cases j <;> first
      | exact False.elim (not_lt_of_ge (by decide) hij)
      | exact diag oriented _
      | exact oriented bc
  · intro i
    fin_cases i <;> first | exact ab | exact bc | exact ca

/-- A quadrangle already suffices without excluding triangles. Rotate by
two steps if the sole potentially nonzero lower corner is occupied. -/
theorem quadrangle_rank (h : Quadrangle N) : 4 ≤ N.rank := by
  obtain ⟨a,b,c,d,ab,bc,cd,da⟩ := h
  by_cases z : N d b = 0
  · exact fourPivot ab bc cd da (diag oriented b) (oriented bc)
      (diag oriented c) z (oriented cd) (diag oriented d)
  · exact fourPivot cd da ab bc (diag oriented d) (oriented da)
      (diag oriented a) (oriented z) (oriented ab) (diag oriented b)


section Three
variable (rk : N.rank ≤ 3) (row : ∀ i, ∃ j, N i j ≠ 0) (col : ∀ j, ∃ i, N i j ≠ 0)
variable {a b c : ι}
include rk

include row in
private theorem enters (ab : N a b ≠ 0) (bc : N b c ≠ 0) (ca : N c a ≠ 0) (i : ι) :
    N i b ≠ 0 ∨ N i c ≠ 0 ∨ N i a ≠ 0 := by
  by_contra! h
  obtain ⟨j, he⟩ := row i
  have hr := fourPivot ab bc ca he (diag oriented b) (oriented bc)
    (diag oriented c) h.1 h.2.1 h.2.2
  omega

include col in
private theorem leaves (ab : N a b ≠ 0) (bc : N b c ≠ 0) (ca : N c a ≠ 0) (i : ι) :
    N a i ≠ 0 ∨ N b i ≠ 0 ∨ N c i ≠ 0 := by
  by_contra! h
  obtain ⟨j, he⟩ := col i
  have hr := fourPivot he ab bc ca h.1 h.2.1 (diag oriented b)
    h.2.2 (oriented bc) (diag oriented c)
  omega

private theorem forbidden (bc : N b c ≠ 0) (ca : N c a ≠ 0)
    {i : ι} (ib : N i b ≠ 0) : N a i = 0 := by
  by_contra ai
  have hr := quadrangle_rank oriented ⟨a,i,b,c,ai,ib,bc,ca⟩
  omega

include row col in
private theorem arcClass (ab : N a b ≠ 0) (bc : N b c ≠ 0) (ca : N c a ≠ 0) (i : ι) :
    N i b ≠ 0 ↔ N c i ≠ 0 := by
  constructor
  · intro ib
    exact ((leaves oriented rk col ab bc ca i).resolve_left
      (not_not.mpr (forbidden oriented rk bc ca ib))).resolve_left
        (not_not.mpr (oriented ib))
  · intro ci
    by_contra hib
    rcases enters oriented rk row ab bc ca i with ib | ic | ia
    · exact ib hib
    · exact ic (oriented ci)
    · exact ci (forbidden oriented rk ab bc ia)

include row col in
private theorem sameRow (ab : N a b ≠ 0) (bc : N b c ≠ 0) (ca : N c a ≠ 0)
    {i : ι} (ib : N i b ≠ 0) (j : ι) : N i j ≠ 0 ↔ N j c ≠ 0 := by
  have ci := (arcClass oriented rk row col ab bc ca i).mp ib
  have ic := oriented ci
  have ia : N i a = 0 := by
    by_contra e
    exact ci (forbidden oriented rk ab bc e)
  rw [arcClass oriented rk row col bc ca ab j]
  constructor
  · intro ij
    by_contra! aj
    have hr := fourPivot bc ca ij ab (diag oriented c) ic ia
      (oriented ca) (diag oriented a) aj
    omega
  · intro aj
    by_contra! ij
    have hr := fourPivot bc ca aj ib (diag oriented c) (oriented ca)
      (diag oriented a) ic ia ij
    omega

include row col in
/-- A rank-three oriented matrix with active row and column at every label
has a directed triangle, and its entire support is cyclic tripartite. -/
theorem rank_three_partition [Nonempty ι] :
    ∃ A B C : Set ι, A.Nonempty ∧ B.Nonempty ∧ C.Nonempty ∧
      Disjoint A B ∧ Disjoint A C ∧ Disjoint B C ∧
      (∀ i, i ∈ A ∨ i ∈ B ∨ i ∈ C) ∧
      ∀ i j, N i j ≠ 0 ↔
        (i ∈ A ∧ j ∈ B) ∨ (i ∈ B ∧ j ∈ C) ∨ (i ∈ C ∧ j ∈ A) := by
  have tri : Triangle N := by
    let x := Classical.arbitrary ι
    obtain ⟨y,xy⟩ := row x
    obtain ⟨z,yz⟩ := row y
    obtain ⟨r,zr⟩ := row z
    obtain ⟨s,rs⟩ := row r
    obtain ⟨t,st⟩ := row s
    apply (shortCycle (le_trans rk (by decide)) oriented xy yz zr rs st).resolve_right
    intro hq
    have hr := quadrangle_rank oriented hq
    omega
  obtain ⟨a,b,c,ab,bc,ca⟩ := tri
  let A := {i | N i b ≠ 0}
  let B := {i | N i c ≠ 0}
  let C := {i | N i a ≠ 0}
  have cover (i) : i ∈ A ∨ i ∈ B ∨ i ∈ C := enters oriented rk row ab bc ca i
  have first {i} (hi : i ∈ A) (j) : N i j ≠ 0 ↔ j ∈ B :=
    sameRow oriented rk row col ab bc ca hi j
  have second {i} (hi : i ∈ B) (j) : N i j ≠ 0 ↔ j ∈ C :=
    sameRow oriented rk row col bc ca ab hi j
  have third {i} (hi : i ∈ C) (j) : N i j ≠ 0 ↔ j ∈ A :=
    sameRow oriented rk row col ca ab bc hi j
  refine ⟨A,B,C,⟨a,ab⟩,⟨b,bc⟩,⟨c,ca⟩,?_,?_,?_,cover,?_⟩
  · exact Set.disjoint_left.mpr fun i hi hj => (first hi i).mpr hj (diag oriented i)
  · exact Set.disjoint_left.mpr fun i hi hj => (third hj i).mpr hi (diag oriented i)
  · exact Set.disjoint_left.mpr fun i hi hj => (second hi i).mpr hj (diag oriented i)
  intro i j
  constructor
  · intro he
    rcases cover i with hi | hi | hi
    · exact .inl ⟨hi, (first hi j).mp he⟩
    · exact .inr (.inl ⟨hi, (second hi j).mp he⟩)
    · exact .inr (.inr ⟨hi, (third hi j).mp he⟩)
  · rintro (⟨hi,hj⟩ | ⟨hi,hj⟩ | ⟨hi,hj⟩)
    · exact (first hi j).mpr hj
    · exact (second hi j).mpr hj
    · exact (third hi j).mpr hj

end Three

end Sic4.PoleCycles

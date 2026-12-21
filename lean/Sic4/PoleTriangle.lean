import Sic4.PoleRankFour
import Sic4.PoleFourExtract
import Sic4.PoleNoTriangle
import Sic4.PoleSquareObstruction

/-! Any actual pole has leading rank four and a critical directed triangle.
The exclusion of four rectangles also applies to a proper subset of the labels. -/
noncomputable section
namespace Sic4.SIC
open IsLocalRing PoleClass PoleReduction PoleScale PoleCycles PolePartition
open scoped Classical
variable {K : Type} [Field K] {V : ValuationSubring K} {R : Reciprocal K (1/5)}
    {A : Gauge R V} {ρ : LogGroup V}

theorem StrictLeading.no_four (hs : StrictLeading A ρ) (c : Ground V)
    {U W Z T : Set (activeRows A)}
    (h : FourBlocks (coreMatrix A) U W Z T) : False := by
  letI := c.two
  letI := c.five
  obtain ⟨B,δ,nd,hd,hb,I,J,L,M,hI,hJ,hL,hM,P,D,E,F,pd,de,ef,fp,pe,df⟩ := hs.four_parts c h
  exact Circuit.impossible (A:=P) (B:=D) (C:=E) (D:=F) ⟨nd,hd,hb,pd,de,ef,fp,pe,df⟩ c

theorem StrictLeading.core_triangle (hs : StrictLeading A ρ) (c : Ground V) :
    Triangle (coreMatrix A) := by
  obtain ⟨⟨i,hi⟩,row,col,ori,nil,pol,_,rk⟩ := hs.active_core c
  letI : Nonempty (activeRows A) := ⟨⟨i,hi⟩⟩
  by_contra ht
  obtain ⟨U,W,Z,T,h⟩ := fourBlocks_of_no_triangle ori rk row col ht (moments_of_matrix nil pol)
  exact hs.no_four c h

theorem StrictLeading.triangle (hs : StrictLeading A ρ) (c : Ground V) :
    Triangle A.leading := by
  obtain ⟨x,y,z,xy,yz,zx⟩ := hs.core_triangle c
  exact ⟨x.val,y.val,z.val,xy,yz,zx⟩

theorem StrictLeading.no_two_component (hs : StrictLeading A ρ) (c : Ground V)
    {H : Set (activeRows A)}
    (shared : ((coreMatrix A).submatrix (Subtype.val : ↥(Hᶜ : Set (activeRows A)) → activeRows A) id).rank ≤ 1)
    (inner : ((coreMatrix A).submatrix (Subtype.val : H → activeRows A) (Subtype.val : H → activeRows A)).rank ≤ 2)
    (outer : ((coreMatrix A).submatrix (Subtype.val : H → activeRows A) id).rank ≤ 3)
    (cycle : Quadrangle (coreMatrix A)) (hH : Moments (coreMatrix A) H)
    (hK : Moments (coreMatrix A) Hᶜ) : False := by
  obtain ⟨_,row,col,ori,_⟩ := hs.active_core c
  exact hs.no_four c (fourBlocks_of_rank (H:=H) row col ori shared inner outer cycle hH hK)

/-- No triangle has weight above three times the critical mean.
Equality is detected on the original Gram by the leading support. -/
theorem StrictLeading.weight_triple (hs : StrictLeading A ρ) (i j k : Label) :
    weight V (R.gram i j * R.gram j k * R.gram k i) ≤ (3:ℕ) • ρ ∧
    (weight V (R.gram i j * R.gram j k * R.gram k i) = (3:ℕ) • ρ ↔
      A.leading i j ≠ 0 ∧ A.leading j k ≠ 0 ∧ A.leading k i ≠ 0) := by
  let w := fun i j => weight V (R.gram i j) - ρ
  have shift : weight V (R.gram i j * R.gram j k * R.gram k i) - (3:ℕ) • ρ =
      w i j + w j k + w k i := by
    rw [weight_add _ (mul_ne_zero (R.gram_ne _ _) (R.gram_ne _ _)) (R.gram_ne _ _),
      weight_add _ (R.gram_ne _ _) (R.gram_ne _ _)]
    dsimp [w]
    abel
  have up : w i j + w j k + w k i ≤ 0 :=
    hs.bounded (.join (.join (.edge i j) (.edge j k)) (.edge k i))
  refine ⟨sub_nonpos.mp (shift.le.trans up), ?_⟩
  rw [← sub_eq_zero,shift,hs.support,hs.support,hs.support]
  change _ ↔ Critical w i j ∧ Critical w j k ∧ Critical w k i
  constructor
  · intro h
    refine ⟨⟨_, .join (.edge j k) (.edge k i), ?_⟩,
      ⟨_, .join (.edge k i) (.edge i j), ?_⟩,
      ⟨_, .join (.edge i j) (.edge j k), ?_⟩⟩
    all_goals exact Eq.trans (by abel) h
  · rintro ⟨⟨x,hx,ex⟩,⟨y,hy,ey⟩,⟨z,hz,ez⟩⟩
    have low : z + y + x ≤ 0 := hs.bounded ((hz.join hy).join hx)
    apply le_antisymm up
    calc
      0 = (w i j + x) + (w j k + y) + (w k i + z) := by rw [ex,ey,ez,zero_add,zero_add]
      _ = (w i j + w j k + w k i) + (z + y + x) := by abel
      _ ≤ _ := add_le_of_nonpos_right low

theorem StrictLeading.max_triple (hs : StrictLeading A ρ) (c : Ground V) :
    ∃ i j k : Label, i ≠ j ∧ j ≠ k ∧ k ≠ i ∧
      weight V (R.gram i j * R.gram j k * R.gram k i) = (3:ℕ) • ρ := by
  obtain ⟨i,j,k,h₁,h₂,h₃⟩ := hs.triangle c
  have ne {i j : Label} (h : A.leading i j ≠ 0) : i ≠ j := by
    rintro rfl
    exact h (hs.oriented h)
  exact ⟨i,j,k,ne h₁,ne h₂,ne h₃,(hs.weight_triple i j k).2.mpr ⟨h₁,h₂,h₃⟩⟩

theorem triangle_of_infinite {a : Label} (hi : (shapeChart a).Infinite) :
    ∃ (K : Type) (_ : Field K) (_ : IsAlgClosed K) (V : ValuationSubring K)
      (_ : ℚ →+* V) (R : Reciprocal K (1/5)) (A : Gauge R V) (ρ : LogGroup V),
      (∀ i, R.gram a i = 1) ∧ StrictLeading A ρ ∧
      A.leading.rank = 4 ∧ (coreMatrix A).rank = 4 ∧ Triangle (coreMatrix A) := by
  obtain ⟨F,hF,hcl,W,c,B,T,d,hb,hs⟩ := critical_of_infinite hi
  exact ⟨F,hF,hcl,W,c,B,T,d,hb,hs,hs.rank_four c,hs.core_rank_four c,hs.core_triangle c⟩

end Sic4.SIC

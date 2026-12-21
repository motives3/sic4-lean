import Sic4.SquareCode
import Sic4.TernarySymmetry
import Sic4.TernaryPlace
import Sic4.SquareRecognition

/-! No new permutation of the reference array appears on squaring
the raw triples. A place over three supplies a finite test. -/

namespace Sic4.Walsh
open SIC Cert IsLocalRing

def SquareAction (σ : Equiv.Perm Label) : Prop :=
  ∀ a i j, standard.triple (σ a) (σ i) (σ j) ^ 2 = standard.triple a i j ^ 2

theorem square_action_of_mem {σ : Equiv.Perm Label} (h : σ ∈ standard.symmetryGroup) :
    SquareAction σ := fun a i j =>
  congrArg (· ^ 2) (((standard.mem_symmetryGroup_iff_triple σ a).mp h i j).symm)

theorem SquareAction.mul {σ τ : Equiv.Perm Label} (h : SquareAction σ) (g : SquareAction τ) :
    SquareAction (σ*τ) := by
  intro i j k
  simp only [Equiv.Perm.mul_apply,h _ _ _,g _ _ _]

theorem SquareAction.codes {σ : Equiv.Perm Label} (h : SquareAction σ) (fix : σ 0 = 0) :
    ∀ x y, squareCode (σ x) (σ y) = squareCode x y := by
  obtain ⟨V,hV⟩ := exists_place_three ℂ
  letI : CharP (ResidueField V) 3 := hV
  obtain ⟨t,j,hj,ht,_,red⟩ := standard_three V
  have paths (a i k : Label) : pathRatio (modelGram t j) (σ a) (σ i) (σ k) ^ 2 =
      pathRatio (modelGram t j) a i k ^ 2 := by
    have e := h a i k
    simp only [chart_triple,Equiv.apply_eq_iff_eq,mul_pow] at e
    have u := mul_right_cancel₀ (pow_ne_zero 2 (show (if a=k then 1 else 1/5 : ℂ) ≠ 0 by
      split <;> norm_num)) e
    rw [sq,sq] at u
    have v := (red (σ a) (σ i) (σ k)).mul (red (σ a) (σ i) (σ k))
    rw [u] at v
    rw [sq,sq]
    exact v.unique ((red a i k).mul (red a i k))
  intro x y
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (ht.trans hj.symm) with e | e
  · have g := paths 0 x y
    rw [fix] at g
    exact recover_code hj (by linear_combination e : t^2 = 2+j) g
  · have g := paths y x 0
    rw [fix,← pathRatio_transpose,← pathRatio_transpose (modelGram t j) 0 x y] at g
    have tr : modelGram t (-j) = (modelGram t j).transpose := Matrix.ext (modelGram_neg t j)
    rw [← tr] at g
    exact recover_code (by rw [neg_sq,hj] : (-j)^2 = -1) (by linear_combination e : t^2 = 2+(-j)) g

theorem SquareAction.mem {σ : Equiv.Perm Label} (h : SquareAction σ) :
    σ ∈ standard.symmetryGroup := by
  haveI := standard_transitive
  obtain ⟨g,hg⟩ := MulAction.exists_smul_eq standard.symmetryGroup (σ 0) (0 : Label)
  let τ := g.val * σ
  have base : τ 0 = 0 := hg
  have p : SquareAction τ := (square_action_of_mem g.property).mul h
  have norm (ρ : Equiv.Perm Label) (hr : ρ ∈ standard.symmetryGroup) (hr0 : ρ 0 = 0)
      (hr1 : ρ (τ 1) = 1) : σ ∈ standard.symmetryGroup := by
    have eq := squareCode_rigid (ρ*τ) (((square_action_of_mem hr).mul p).codes (by
      rw [Equiv.Perm.mul_apply,base,hr0])) hr1
    have e : σ = (ρ * g.val)⁻¹ := by
      apply eq_inv_of_mul_eq_one_right
      rw [mul_assoc]
      exact eq
    rw [e]
    exact standard.symmetryGroup.inv_mem (standard.symmetryGroup.mul_mem hr g.property)
  rcases squareCode_first _ (p.codes base) with a | b | c
  · exact norm 1 (Subgroup.one_mem _) rfl a
  · exact norm (cycle * cycle) (Subgroup.mul_mem _ cycle_mem cycle_mem) rfl (by rw [b];rfl)
  · exact norm cycle cycle_mem rfl (by rw [c];rfl)

end Sic4.Walsh

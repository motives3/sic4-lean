import Sic4.TernaryOrbitWords
import Sic4.TernaryEquations
import Sic4.TernaryMoments

/-! Expressions for moving the marked point and reversing a path.
Each word denotes a commutative monomial in entries of a marked chart. -/
noncomputable section
namespace Sic4.SIC
open IsLocalRing FourierTail Finset

abbrev Orientation := Bool × Equiv.Perm Label

def reverseLetter (a : Label) (l : Letter) : Letter :=
  if l.1 = a ∨ l.2 = a then l else l.swap

def reroot (a : Label) (σ : Equiv.Perm Label) (w : List Letter) : List Letter :=
  w.flatMap fun l => [(σ a,σ l.1),(σ l.1,σ l.2),(σ l.2,σ a)]

def edgeFactor (a : Label) (w : List Letter) : ℕ :=
  (w.map fun l => if l.2 = a then 1 else 5).prod

private theorem reweight (S : SIC) (a : Label) (e σ : Equiv.Perm Label)
    (x y : Label) :
    (↑(if y = a then 1 else 5 : ℕ) : ℂ) *
      (S.chartGram (e a) (e (σ a)) (e (σ x)) * S.chartGram (e a) (e (σ x)) (e (σ y)) *
        S.chartGram (e a) (e (σ y)) (e (σ a))) =
      S.chartGram (e (σ a)) (e (σ x)) (e (σ y)) := by
  have cyc : ∀ i j k, S.chartGram (e a) i j * S.chartGram (e a) j k *
      S.chartGram (e a) k i = S.triple i j k := by
    intro i j k
    simp only [chartGram,Matrix.of_apply,triple]
    have nz := S.overlap_nonzero
    field_simp [nz]
  rw [cyc,chart_triple]
  by_cases q : y = a
  · simp [q]
  · simp [q,Ne.symm q]
    ring

private theorem reweight_all (S : SIC) (a : Label) (e σ : Equiv.Perm Label)
    (w : List Letter) :
    ↑(edgeFactor a w) * wordVal ((S.chartGram (e a)).submatrix e e) (reroot a σ w) =
    wordVal ((S.chartGram (e (σ a))).submatrix (e*σ : Equiv.Perm Label) (e*σ : Equiv.Perm Label)) w := by
  induction w with
  | nil => simp [edgeFactor,wordVal,reroot]
  | cons l w ih =>
    simp only [edgeFactor,wordVal,reroot,List.flatMap_cons,List.map_cons,List.prod_cons,
      List.cons_append,List.nil_append,Nat.cast_mul,Matrix.submatrix_apply,
      Equiv.Perm.mul_apply] at ih ⊢
    rw [← reweight S a e σ l.1 l.2,← ih]
    ring

private theorem conj_chart (S : SIC) (a i j : Label) (x : i ≠ a) (y : j ≠ a) :
    S.conjugateFrame.chartGram a i j = S.chartGram a j i := by
  have t : S.conjugateFrame.triple a i j = S.triple a j i := by
    have swap (u v : Vec) : star (overlap u v) = overlap v u := by
      rw [overlap,overlap,← Matrix.star_dotProduct]
    rw [conjugateFrame_triple]
    simp only [triple,StarMul.star_mul,swap]
    ring
  rw [chart_triple,chart_triple,if_neg y.symm,if_neg x.symm] at t
  exact mul_right_cancel₀ (by norm_num) t

private theorem fixed_column (S : SIC) (a i : Label) :
    S.chartGram a i a = if i = a then 1 else 1/5 := by
  have m := S.chartGram_mem a
  split
  · subst i; exact m.2.1 _
  · rename_i h
    simpa only [m.2.2.2,mul_one] using m.2.2.1 i a h

theorem flip_copy (S : SIC) (a : Label) (b : Bool) (e : Equiv.Perm Label) (l : Letter) :
    (copyChart S a (b,e)).val (reverseLetter a l).1 (reverseLetter a l).2 =
      (copyChart S a (!b,e)).val l.1 l.2 := by
  obtain ⟨x,y⟩ := l
  let T (c : Bool) := if c then S.conjugateFrame else S
  change (T b).chartGram (e a) (e (reverseLetter a (x,y)).1) (e (reverseLetter a (x,y)).2) =
    (T (!b)).chartGram (e a) (e x) (e y)
  by_cases u : x = a
  · subst x
    simp only [reverseLetter,true_or,if_true,((T b).chartGram_mem (e a)).2.2.2,
      ((T (!b)).chartGram_mem (e a)).2.2.2]
  by_cases v : y = a
  · subst y
    simp only [reverseLetter,or_true,if_true,fixed_column]
  simp only [reverseLetter,u,v,or_self,if_false,Prod.swap_prod_mk]
  cases b
  · exact (conj_chart S _ _ _ (e.injective.ne u) (e.injective.ne v)).symm
  · exact conj_chart S _ _ _ (e.injective.ne v) (e.injective.ne u)

theorem flip_word (S : SIC) (a : Label) (b : Bool) (e : Equiv.Perm Label) (w : List Letter) :
    wordVal (copyChart S a (b,e)).val (w.map (reverseLetter a)) =
      wordVal (copyChart S a (!b,e)).val w := by
  simp only [wordVal,List.map_map,Function.comp_def,flip_copy]

theorem copy_move (S : SIC) (a : Label) (b : Bool) (e σ : Equiv.Perm Label) (w : List Letter) :
    ↑(edgeFactor a w) * wordVal (copyChart S a (b,e)).val (reroot a σ w) =
    wordVal (copyChart S a (b,e*σ)).val w := by
  cases b
  · exact reweight_all S a e σ w
  · exact reweight_all S.conjugateFrame a e σ w

end Sic4.SIC

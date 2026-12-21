import Sic4.TernaryWord
import Sic4.TernaryPhysical

/-! Equations for a reduced functional on words. Only the complete
weighted sums must be integral, even when individual weights have poles. -/

noncomputable section
namespace Sic4.SIC
open IsLocalRing FourierTail Finset

/-- The order-five minor with row list p and column list q has one such
word per permutation. Both lists may contain repeated labels. -/
def minorWord (p q : Fin 5 → Label) (σ : Equiv.Perm (Fin 5)) : List Letter :=
  List.ofFn fun i => (p (σ i), q i)

/-- Each matrix equation may be multiplied by an arbitrary monomial.
The functional g need not be multiplicative or have constant term one. -/
def WordEquations {F : Type} [Field F] (a : Label) (g : List Letter → F) : Prop :=
  (∀ w w' : List Letter, w.Perm w' → g w = g w') ∧
  (∀ i w, g ((i,i)::w) = g w) ∧
  (∀ i w, g ((a,i)::w) = g w) ∧
  (∀ i j w, i ≠ j → 5 * g ((i,j)::(j,i)::w) = g w) ∧
  (∀ i j w, ∑ k, g ((i,k)::(k,j)::w) = 4 * g ((i,j)::w)) ∧
  (∀ i j k l w, 5 * (∑ u, g ((i,u)::(u,j)::(k,u)::(u,l)::w)) =
    4 * (g ((i,l)::(k,j)::w) + g ((i,j)::(k,l)::w))) ∧
  (∀ p q w, ∑ σ : Equiv.Perm (Fin 5),
    ((Equiv.Perm.sign σ : ℤ) : F) * g (minorWord p q σ ++ w) = 0)

private theorem square_word {a : Label} (G : shapeChart a) (i j : Label) :
    ∑ k, G.val i k * G.val k j = 4 * G.val i j := by
  obtain ⟨R,h⟩ := Reciprocal.of_gram_rank_le G.val G.property.1 G.property.2.1
    G.property.2.2.1 (by norm_num)
  rw [← h]
  exact R.gram_square R.forced_angle i j

private theorem polarized_word {a : Label} (G : shapeChart a) (i j k l : Label) :
    5 * (∑ u, (G.val i u * G.val u j) * (G.val k u * G.val u l)) =
      4 * (G.val i l * G.val k j + G.val i j * G.val k l) := by
  obtain ⟨R,h⟩ := Reciprocal.of_gram_rank_le G.val G.property.1 G.property.2.1
    G.property.2.2.1 (by norm_num)
  rw [← h,mul_add,← mul_assoc 4 _ (R.gramMatrix k l)]
  exact PoleReduction.polarized_gram R i j k l

private theorem minor_word {a : Label} (G : shapeChart a) (p q : Fin 5 → Label) :
    ∑ σ : Equiv.Perm (Fin 5),
      ((Equiv.Perm.sign σ : ℤ) : ℂ) * wordVal G.val (minorWord p q σ) = 0 := by
  have det : (G.val.submatrix p q).det = 0 := by
    by_contra ne
    have hu := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr ne)
    obtain ⟨L,R,eq⟩ := Reciprocal.rank_factor _ G.property.1
    have d : G.val.submatrix p q = L.submatrix p id * R.submatrix id q := by
      rw [eq]
      rfl
    have h := (Matrix.rank_mul_le_left (L.submatrix p id) (R.submatrix id q)).trans
      (L.submatrix p id).rank_le_card_width
    rw [← d,Fintype.card_fin] at h
    rw [Matrix.rank_of_isUnit _ hu, Fintype.card_fin] at h
    exact (by decide : ¬ 5 ≤ 4) h
  simpa only [Matrix.det_apply', Matrix.submatrix_apply, wordVal, minorWord,
    List.map_ofFn, List.prod_ofFn, Function.comp_apply] using det

variable {V : ValuationSubring ℂ} {a : Label} {I : Type} [Fintype I]

/-- Every linear relation with coefficients in the valuation ring
that holds pointwise on the support descends after applying the
weighted functional, including all its monomial multiples. -/
theorem residue_word_relation (P : I → shapeChart a) (c : I → ℂ)
    (g : List Letter → ResidueField V)
    (r : ∀ w, Reduces V (∑ i, c i * wordVal (P i).val w) (g w))
    {J : Type} [Fintype J] (b : J → V) (t : J → List Letter)
    (h : ∀ i, ∑ j, (b j : ℂ) * wordVal (P i).val (t j) = 0) (w : List Letter) :
    ∑ j, residue V (b j) * g (t j ++ w) = 0 := by
  have s := reduces_sum fun j =>
    (show Reduces V (b j : ℂ) (residue V (b j)) from ⟨b j,rfl,rfl⟩).mul (r (t j ++ w))
  apply s.unique
  have z : ∑ j, (b j : ℂ) * (∑ i, c i * wordVal (P i).val (t j ++ w)) = 0 := by
    simp only [mul_sum]
    rw [sum_comm]
    apply sum_eq_zero
    intro i _
    calc
      _ = (c i * wordVal (P i).val w) * ∑ j, (b j : ℂ) * wordVal (P i).val (t j) := by
        rw [mul_sum]
        apply sum_congr rfl
        intro j _
        simp only [wordVal,List.map_append,List.prod_append]
        ring
      _ = 0 := by rw [h,mul_zero]
  rw [z]
  exact ⟨0,rfl,map_zero _⟩

/-- Tightness, the full polarized second moment and the rank minors
survive even when no individual weight admits a residue. -/
theorem residue_equations (P : I → shapeChart a) (c : I → ℂ)
    (g : List Letter → ResidueField V)
    (r : ∀ w, Reduces V (∑ i, c i * wordVal (P i).val w) (g w)) :
    WordEquations a g := by
  have four : Reduces V 4 4 := by simpa using reduces_nat V 4
  have five : Reduces V 5 5 := by simpa using reduces_nat V 5
  have same {u v : List Letter} (h : ∀ i, wordVal (P i).val u = wordVal (P i).val v) :
      g u = g v := by
    have q := r u
    simp only [h] at q
    exact q.unique (r v)
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · intro w w' e
    apply same
    exact fun i => (e.map (fun k : Letter => (P i).val k.1 k.2)).prod_eq
  · intro i w
    apply same
    intro b
    simp only [wordVal,List.map_cons,List.prod_cons,(P b).property.2.1,one_mul]
  · intro i w
    apply same
    intro b
    simp only [wordVal,List.map_cons,List.prod_cons,(P b).property.2.2.2,one_mul]
  · intro i j w ne
    have q := five.mul (r ((i,j)::(j,i)::w))
    have e : 5 * (∑ b, c b * wordVal (P b).val ((i,j)::(j,i)::w)) =
        ∑ b, c b * wordVal (P b).val w := by
      rw [mul_sum]
      apply sum_congr rfl
      intro b _
      simp only [wordVal,List.map_cons,List.prod_cons,← mul_assoc ((P b).val i j),
        (P b).property.2.2.1 i j ne]
      ring
    rw [e] at q
    exact q.unique (r w)
  · intro i j w
    have q := reduces_sum fun k => r ((i,k)::(k,j)::w)
    have e : (∑ k, ∑ b, c b * wordVal (P b).val ((i,k)::(k,j)::w)) =
        4 * (∑ b, c b * wordVal (P b).val ((i,j)::w)) := by
      rw [sum_comm,mul_sum]
      apply sum_congr rfl
      intro b _
      simp only [wordVal,List.map_cons,List.prod_cons,
        ← mul_assoc ((P b).val i _),← mul_sum,← sum_mul,square_word]
      ring
    rw [e] at q
    exact q.unique (four.mul (r _))
  · intro i j k l w
    have q := five.mul (reduces_sum fun u => r ((i,u)::(u,j)::(k,u)::(u,l)::w))
    have e : 5 * (∑ u, ∑ b, c b * wordVal (P b).val ((i,u)::(u,j)::(k,u)::(u,l)::w)) =
        4 * ((∑ b, c b * wordVal (P b).val ((i,l)::(k,j)::w)) +
          (∑ b, c b * wordVal (P b).val ((i,j)::(k,l)::w))) := by
      rw [sum_comm,← sum_add_distrib,mul_sum,mul_sum]
      apply sum_congr rfl
      intro b _
      have cons (a b : Label) (v : List Letter) (G : Matrix Label Label ℂ) :
          wordVal G ((a,b)::v) = G a b * wordVal G v := rfl
      have reorder (r s t v z : ℂ) : r * (s * (t * (v * z))) = (r*s) * (t*v) * z := by ring
      simp only [cons,reorder ((P b).val i _),← mul_sum,← sum_mul]
      linear_combination c b * wordVal (P b).val w * polarized_word (P b) i j k l
    rw [e] at q
    exact q.unique (four.mul ((r _).add (r _)))
  · intro p q w
    have h := residue_word_relation P c g r
      (fun σ : Equiv.Perm (Fin 5) => ((Equiv.Perm.sign σ : ℤ) : V)) (minorWord p q)
    have h0 (i : I) : ∑ σ : Equiv.Perm (Fin 5),
        (((Equiv.Perm.sign σ : ℤ) : V) : ℂ) * wordVal (P i).val (minorWord p q σ) = 0 := by
      change ∑ σ : Equiv.Perm (Fin 5),
        V.toSubring.subtype ((Equiv.Perm.sign σ : ℤ) : V) *
          wordVal (P i).val (minorWord p q σ) = 0
      simpa only [map_intCast] using (minor_word (P i) p q)
    simpa only [map_intCast] using h h0 w

end Sic4.SIC

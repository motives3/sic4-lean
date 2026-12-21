import Sic4.TernaryModelData
import Sic4.ChartGauge

/-! The complex algebraic model for either sign of the square root
of five. The dual vectors reverse the sign of w, keeping z fixed. -/
noncomputable section
namespace Sic4.Walsh
open Matrix
open scoped Matrix

private def product (z w a b : ℂ) (p q : Fin 4) : ℂ :=
  let v := modelSeed z (-w) p
  let u := modelSeed z w q
  v 0 * u 0 + a * v 1 * u 1 + b * v 2 * u 2 + a * b * v 3 * u 3

private def bitPair (x y : Fin 2) : ℂ := modelSign ℂ x * modelSign ℂ y

private theorem bitPair_eq (x y : Fin 2) : bitPair x y = if x=y then 1 else -1 := by
  fin_cases x <;> fin_cases y <;> norm_num [bitPair, modelSign]

private theorem bitPair_sq (x y : Fin 2) : (bitPair x y)^2 = 1 := by
  rw [bitPair_eq]
  split <;> norm_num

private theorem ray_product (z w : ℂ) (x y : Label) :
    modelRay z (-w) x ⬝ᵥ modelRay z w y =
      product z w (bitPair (decode x).2.1 (decode y).2.1)
        (bitPair (decode x).2.2 (decode y).2.2) (decode x).1 (decode y).1 := by
  simp [modelRay, product, bitPair, dotProduct, Fin.sum_univ_four]
  ring

private theorem same_product (z w a b : ℂ) (hw : w^2 = -1) (p : Fin 4) :
    product z w a b p p =
      (1+a)*(1+b) + (z^2-1) * ![1, a, b, a*b] p := by
  fin_cases p <;> simp [product, modelSeed] <;> ring_nf <;> simp only [hw] <;> ring

set_option maxHeartbeats 1200000 in
private theorem cross_product (z w a b : ℂ) (hw : w^2 = -1)
    (ha : a^2 = 1) (hb : b^2 = 1) (p q : Fin 4) (ne : p ≠ q) :
    product z w a b p q * product z w a b q p = 2*z^2 + 2 := by
  have hw4 : w^4 = 1 := by rw [show (4:ℕ)=2*2 by rfl, pow_mul, hw]; norm_num
  fin_cases p <;> fin_cases q <;> try exact (ne rfl).elim
  all_goals
    simp [product, modelSeed]
    ring_nf
    simp only [hw,hw4,ha,hb]
    ring

private theorem diagonal_product (z w : ℂ) (hw : w^2 = -1) (x : Label) :
    modelRay z (-w) x ⬝ᵥ modelRay z w x = z^2+3 := by
  rw [ray_product, bitPair_eq, bitPair_eq, if_pos rfl, if_pos rfl, same_product z w _ _ hw]
  generalize (decode x).1 = p
  fin_cases p <;> simp <;> ring

private theorem paired_product (z w : ℂ) (hz : (z^2-2)^2=5) (hw : w^2 = -1)
    (x y : Label) (ne : x ≠ y) :
    (modelRay z (-w) x ⬝ᵥ modelRay z w y) * (modelRay z (-w) y ⬝ᵥ modelRay z w x) =
      (z^2+3)^2 / 5 := by
  have comm (a b : Fin 2) : bitPair b a = bitPair a b := mul_comm _ _
  rw [ray_product, ray_product, comm (decode x).2.1 (decode y).2.1,
    comm (decode x).2.2 (decode y).2.2]
  have ha := bitPair_sq (decode x).2.1 (decode y).2.1
  have hb := bitPair_sq (decode x).2.2 (decode y).2.2
  by_cases e : (decode x).1 = (decode y).1
  · have zero : (1 + bitPair (decode x).2.1 (decode y).2.1) *
        (1 + bitPair (decode x).2.2 (decode y).2.2) = 0 := by
      rw [bitPair_eq,bitPair_eq]
      split
      · rename_i h
        have h' : (decode x).2.2 ≠ (decode y).2.2 :=
          fun g => ne (decode.injective (Prod.ext e (Prod.ext h g)))
        rw [if_neg h']
        ring
      · ring
    have wt (a b : ℂ) (h : a^2=1) (k : b^2=1) (p : Fin 4) :
        (![1, a, b, a*b] p)^2=1 := by
      fin_cases p <;> simp [mul_pow,h,k]
    rw [e,same_product z w _ _ hw,zero,zero_add,← sq,mul_pow,wt _ _ ha hb]
    linear_combination 4/5 * hz
  · rw [cross_product z w _ _ hw ha hb _ _ e]
    linear_combination -1/5 * hz

theorem modelGram_mem {z w : ℂ} (hz : (z^2-2)^2=5) (hw : w^2 = -1) :
    modelGram z w ∈ SIC.rawShapes := by
  have n : z^2+3 ≠ 0 := by
    intro h
    have r : z^2 - 2 = -5 := by linear_combination h
    rw [r] at hz
    norm_num at hz
  refine ⟨?_,?_,?_⟩
  · let A : Matrix Label (Fin 4) ℂ := Matrix.of (modelRay z (-w))
    let B : Matrix (Fin 4) Label ℂ := Matrix.of fun k v => modelRay z w v k / (z^2+3)
    have m : modelGram z w = A * B := by
      ext x y
      simp only [A, B, modelGram, of_apply, mul_apply, dotProduct, Finset.sum_div, mul_div_assoc]
    rw [m]
    exact (rank_mul_le_left _ _).trans (by simpa using A.rank_le_card_width)
  · intro x
    rw [modelGram, of_apply, diagonal_product _ _ hw, div_self n]
  · intro x y ne
    rw [modelGram, of_apply, of_apply, div_mul_div_comm, paired_product _ _ hz hw x y ne, ← sq]
    field_simp

theorem modelChart_mem {z w : ℂ} (hz : (z^2-2)^2=5) (hw : w^2 = -1) (a : Label) :
    modelChart z w a ∈ SIC.shapeChart a :=
  SIC.normalizeAt_mem a (modelGram_mem hz hw)

end Sic4.Walsh

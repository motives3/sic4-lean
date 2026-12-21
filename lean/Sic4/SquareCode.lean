import Sic4.TernaryCertChart

/-! The squared entries of the residue chart distinguish the marked
reference array. These tests use its existing packed certificate. -/
namespace Sic4.Walsh.Cert
variable {F : Type} [Field F] [CharP F 3] {t j : F}

private def fourth (a : ℕ) := times (times a a) (times a a)
private def high (a : ℕ) := let b := fourth (fourth a); times b (fourth b)

private theorem inverse_check : ∀ a : Fin 81, a.val ≠ 0 → high a.val = 1 := by
  decide +kernel

private theorem pack_bound (a b c d : ℕ) : pack a b c d < 81 := by
  unfold pack
  omega

private theorem recover (q : t^4 = t^2+1) (a b : ℕ) (ha : a < 81) (hb : b < 81)
    (e : eval t a = eval t b) : a = b := by
  let c := plus a (times 2 b)
  have hc : c < 81 := pack_bound ..
  have two : eval t 2 = -1 := by
    norm_num [eval,d0,d1,d2,d3]
    linear_combination three_zero F
  have zero : eval t c = 0 := by
    unfold c
    rw [eval_plus,eval_times q,two,e,neg_one_mul,add_neg_cancel]
  have z : c = 0 := by
    by_contra ne
    have r := congrArg (eval t) (inverse_check ⟨c,hc⟩ ne)
    change eval t (high c) = eval t 1 at r
    simp only [high,fourth,eval_times q,zero,zero_mul,eval_one] at r
    exact zero_ne_one r
  change plus a (times 2 b) = 0 at z
  have cancel : ∀ u v : Fin 81, plus u.val (times 2 v.val) = 0 → u = v := by
    decide +kernel
  exact congrArg Fin.val (cancel ⟨a,ha⟩ ⟨b,hb⟩ z)

private def site : Label → Site :=
  ![(0,0),(2,0),(0,2),(2,2),(1,0),(3,0),(1,2),(3,2),
    (0,3),(2,3),(0,1),(2,1),(3,3),(1,3),(3,1),(1,1)]

private theorem site_ok (x : Label) : weylLabel (site x) = x := by
  fin_cases x <;> rfl

def squareCode (x y : Label) : ℕ :=
  let n := codeC (site x) (site y)
  times n n

theorem recover_code (hj : j^2 = -1) (ht : t^2 = 2+j) {x y u v : Label}
    (h : modelChart t j 0 x y ^ 2 = modelChart t j 0 u v ^ 2) :
    squareCode x y = squareCode u v := by
  have q := quartic hj ht
  refine recover q (squareCode x y) (squareCode u v) (pack_bound ..) (pack_bound ..) ?_
  simp only [squareCode,eval_times q,chart_eval hj ht,site_ok]
  simpa only [sq] using h

/-- Two rows of the residue table determine every label once 0 and
1 are fixed. The image of 8 first resolves the ambiguity between 4 and 6. -/
theorem squareCode_rigid (σ : Equiv.Perm Label)
    (p : ∀ x y, squareCode (σ x) (σ y) = squareCode x y) (one : σ 1 = 1) : σ = 1 := by
  have fix4 : ∀ i j : Label, squareCode 1 i = squareCode 1 4 →
      squareCode 1 j = squareCode 1 8 → squareCode i j = squareCode 4 8 → i = 4 := by
    decide +kernel
  have row1 (j : Label) : squareCode 1 (σ j) = squareCode 1 j := by
    simpa only [one] using p 1 j
  have four := fix4 _ _ (row1 4) (row1 8) (p 4 8)
  have distinguish : ∀ i j : Label, squareCode 1 i = squareCode 1 j →
      squareCode 4 i = squareCode 4 j → i = j ∨ i = 4 ∨ j = 4 := by
    decide +kernel
  apply Equiv.ext
  intro j
  change σ j = j
  rcases distinguish _ _ (row1 j) (by simpa only [four] using p 4 j) with h|h|h
  · exact h
  · rw [σ.injective (h.trans four.symm),four]
  · rw [h,four]

theorem squareCode_first (σ : Equiv.Perm Label)
    (p : ∀ x y, squareCode (σ x) (σ y) = squareCode x y) :
    σ 1 = 1 ∨ σ 1 = 2 ∨ σ 1 = 3 := by
  have h : ∀ i j : Label, squareCode i j = squareCode 1 2 →
      i = 1 ∨ i = 2 ∨ i = 3 := by decide +kernel
  exact h _ _ (p 1 2)

end Sic4.Walsh.Cert

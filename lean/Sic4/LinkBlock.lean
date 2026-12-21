import Sic4.LinkBorder

/-! The four natural Walsh blocks in the standard SIC. -/

noncomputable section
namespace Sic4.Link
open Walsh

private def columnSign (a : Label) : ℝ :=
  weight (decode a).1 (sgn (decode a).2.1) (sgn (decode a).2.2)

private theorem sign_square (a : Label) : (columnSign a)^2 = 1 := by
  have sq (i : Fin 2) : (sgn i)^2 = 1 := by rw [sq,signs,if_pos rfl]
  exact weight_sq _ _ _ (sq _) (sq _)

private theorem weight_product (s : Fin 4) (u v t w : ℝ) :
    weight s (u*t) (v*w) = weight s u v * weight s t w := by
  fin_cases s <;> simp [weight]
  ring

private theorem scale_factor :
    normalizer^2 * (amplitude^2 - 1) = Real.sqrt 5 / 5 := by
  have e := normalizer_eq
  rw [amplitude_eq] at e ⊢
  linear_combination Real.sqrt 5 / 5 * e -
    normalizer^2 / 5 * Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)

private theorem raw_edge (a b : Label) (ab : a ≠ b) (same : (decode a).1 = (decode b).1) :
    overlap (standard.v a) (standard.v b) =
      ((Real.sqrt 5 / 5 * (columnSign a * columnSign b) : ℝ) : ℂ) := by
  have zero : (1 + sgn (decode a).2.1 * sgn (decode b).2.1) *
      (1 + sgn (decode a).2.2 * sgn (decode b).2.2) = 0 := by
    rw [signs,signs]
    split
    · rename_i h
      have ne : (decode a).2.2 ≠ (decode b).2.2 :=
        fun e => ab (decode.injective (Prod.ext same (Prod.ext h e)))
      rw [if_neg ne]
      ring
    · ring
  change overlap ((normalizer : ℂ) • raw amplitude (decode a))
    ((normalizer : ℂ) • raw amplitude (decode b)) = _
  rw [scale_overlap,raw,raw,masked_overlap,same,same_seed,zero,zero_add,← Complex.ofReal_mul,
    ← mul_assoc,scale_factor,weight_product]
  unfold columnSign
  rw [same]

private theorem column_overlap (s t : ℝ) (u v : Vec) :
    overlap ((s : ℂ) • u) ((t : ℂ) • v) = ((s*t : ℝ) : ℂ) * overlap u v := by
  have h : star ((s : ℂ) • u) = (s : ℂ) • star u := by
    funext j
    simp [Complex.star_def,mul_comm]
  rw [overlap,h,smul_dotProduct,dotProduct_smul,
    smul_eq_mul,smul_eq_mul,Complex.ofReal_mul,mul_assoc]
  rfl

private def aligned : SIC where
  v a := (columnSign a : ℂ) • standard.v a
  unit a := by
    rw [column_overlap,← sq,sign_square,Complex.ofReal_one,one_mul,standard.unit]
  angle a b ab := by
    rw [column_overlap,map_mul,Complex.normSq_ofReal,← sq,mul_pow,sign_square,
      sign_square,one_mul,one_mul,standard.angle a b ab]

private theorem aligned_equiv : aligned.EquivalentVia standard 1 := by
  refine ⟨1,by simp,fun a => ⟨(columnSign a : ℂ),?_,?_⟩⟩
  · rw [Complex.normSq_ofReal,← sq,sign_square]
  · rw [Matrix.one_mulVec,Equiv.Perm.one_apply]
    rfl

private theorem aligned_edge (a b : Label) (ab : a ≠ b) (same : (decode a).1 = (decode b).1) :
    overlap (aligned.v a) (aligned.v b) = (Real.sqrt 5 : ℂ)/5 := by
  change overlap ((columnSign a : ℂ) • standard.v a) ((columnSign b : ℂ) • standard.v b) = _
  rw [column_overlap, raw_edge a b ab same, ← Complex.ofReal_mul,
    mul_left_comm, ← sq, mul_pow, sign_square, sign_square]
  simp

private def label (s j : Fin 4) : Label :=
  decode.symm (s, (finProdFinEquiv (m := 2) (n := 2)).symm j)

private def slot (a : Label) : Fin 4 :=
  (finProdFinEquiv (m := 2) (n := 2)) (decode a).2

private theorem label_seed (s j : Fin 4) : (decode (label s j)).1 = s := by
  simp [label]

private theorem label_slot (s : Fin 4) (a : Label) (h : s = (decode a).1) :
    label s (slot a) = a := by
  simp [label,slot,h]

private theorem label_inj (s : Fin 4) : Function.Injective (label s) := by
  have inv : Function.LeftInverse slot (label s) := by
    intro i
    simp [label,slot]
  exact inv.injective

private def block (s : Fin 4) : Quartet aligned where
  b := label s
  inj := label_inj s
  gram i j ne := aligned_edge _ _ ((label_inj s).ne ne)
    ((label_seed s i).trans (label_seed s j).symm)

theorem standard_block (a b k : Label) (ab : a ≠ b) (ak : a ≠ k) (bk : b ≠ k)
    (same : (Walsh.decode a).1 = (Walsh.decode b).1) :
    if (Walsh.decode b).1 = (Walsh.decode k).1 then x standard a b k = 1
    else cut (x standard a b k) = 0 := by
  let Q := block (decode b).1
  have ha : Q.b (slot a) = a := label_slot _ a same.symm
  have hb : Q.b (slot b) = b := label_slot _ b rfl
  have nab : slot a ≠ slot b := fun e => ab (ha.symm.trans ((congrArg Q.b e).trans hb))
  have tx : x aligned a b k = x standard a b k := transfer aligned_equiv a b k
  rw [← tx]
  split
  · rename_i h
    have hk : Q.b (slot k) = k := label_slot _ k h
    have nak : slot a ≠ slot k := fun e => ak (ha.symm.trans ((congrArg Q.b e).trans hk))
    have nbk : slot b ≠ slot k := fun e => bk (hb.symm.trans ((congrArg Q.b e).trans hk))
    simpa only [ha,hb,hk] using internal Q _ _ _ nab nak nbk
  · rename_i h
    have hk : k ∈ Q.rest := by
      apply (Q.mem_rest k).mpr
      intro i eq
      exact h ((label_seed (decode b).1 i).symm.trans (congrArg (fun z => (decode z).1) eq))
    simpa only [ha,hb] using external Q _ _ nab k hk

end Sic4.Link

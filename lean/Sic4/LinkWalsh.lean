import Sic4.LinkSums
import Sic4.Example
import Sic4.ExampleOrbit
import Sic4.Triple

/-! The two cubic edge moments in the standard Walsh configuration. -/

namespace Sic4.Link
open Finset

noncomputable def cubic (S : SIC) (a b : Label) : ℝ :=
  ∑ k ∈ away a b, (x S a b k)^3

namespace WalshCheck
open Sic4.Walsh

/- Integer coordinates in the basis 1, √5, t, t√5 with t² = 2 + √5. -/
abbrev Q := ℤ × ℤ
abbrev R := Q × Q
abbrev C := R × R

def mulQ (a b : Q) : Q := (a.1*b.1 + 5*a.2*b.2, a.1*b.2 + a.2*b.1)
def mulR (a b : R) : R :=
  (mulQ a.1 b.1 + mulQ (2,1) (mulQ a.2 b.2), mulQ a.1 b.2 + mulQ a.2 b.1)
def mulC (a b : C) : C :=
  (mulR a.1 b.1 - mulR a.2 b.2, mulR a.1 b.2 + mulR a.2 b.1)
def conjC (a : C) : C := (a.1, -a.2)
def intC (n : ℤ) : C := (((n,0),0),0)
def imag : C := (0,((1,0),0))
def root : C := (((0,0),(1,0)),0)

def vec (i : Fin 4) : Fin 4 → C :=
  ![![root, intC 1, intC 1, intC 1], ![imag, root, intC 1, -imag],
    ![imag, imag, root, intC (-1)], ![imag, intC 1, -imag, root]] i

def twist (a b : Fin 2) (z : C) : C := if a = b then z else -z

def entry (a b : Label) : C :=
  let i := decode a
  let j := decode b
  let w := fun k => mulC (conjC (vec i.1 k)) (vec j.1 k)
  let r := twist i.2.1 j.2.1
  let s := twist i.2.2 j.2.2
  w 0 + r (w 1) + s (w 2) + r (s (w 3))

def cube (z : R) : R := mulR (mulR z z) z

def count (a b k : Label) : R :=
  if k = a ∨ k = b then 0 else
    cube (mulC (mulC (entry a b) (entry b k)) (entry k a)).1

def rhs (a b : Label) : R :=
  mulR (cube ((16,8),0))
    (if (decode a).1 = (decode b).1 then ((-6,4),0) else ((-12,7),0))

def total (a b : Label) : R := (List.ofFn (count a b)).sum
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
theorem tabulate : ∀ b : Label, (0 : Label) ≠ b → total 0 b = rhs 0 b := by decide +kernel

noncomputable section

def evalQ (z : Q) : ℝ := z.1 + z.2 * Real.sqrt 5
def evalR (z : R) : ℝ := evalQ z.1 + evalQ z.2 * amplitude
def evalC (z : C) : ℂ := ⟨evalR z.1, evalR z.2⟩

theorem valQ_add (a b : Q) : evalQ (a+b) = evalQ a + evalQ b := by
  simp [evalQ]
  ring

theorem valQ_mul (a b : Q) : evalQ (mulQ a b) = evalQ a * evalQ b := by
  simp [evalQ, mulQ]
  linear_combination -(a.2 : ℝ) * (b.2 : ℝ) * Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)

theorem valR_add (a b : R) : evalR (a+b) = evalR a + evalR b := by
  simp [evalR, valQ_add]
  ring

theorem valR_neg (a : R) : evalR (-a) = -evalR a := by
  simp [evalR, evalQ]
  ring

theorem valR_mul (a b : R) : evalR (mulR a b) = evalR a * evalR b := by
  have two : evalQ (2,1) = 2 + Real.sqrt 5 := by norm_num [evalQ]
  simp only [evalR, mulR, valQ_add, valQ_mul, two]
  linear_combination -evalQ a.2 * evalQ b.2 * amplitude_eq

theorem valC_add (a b : C) : evalC (a+b) = evalC a + evalC b := by
  apply Complex.ext <;> simp [evalC, valR_add]

theorem valC_neg (a : C) : evalC (-a) = -evalC a := by
  apply Complex.ext <;> simp [evalC, valR_neg]

theorem valC_mul (a b : C) : evalC (mulC a b) = evalC a * evalC b := by
  apply Complex.ext <;> simp [evalC, mulC, sub_eq_add_neg, valR_neg, valR_mul, valR_add]

theorem valC_star (a : C) : evalC (conjC a) = star (evalC a) := by
  apply Complex.ext <;> simp [evalC, conjC, valR_neg, Complex.star_def]

theorem val_vec (i k : Fin 4) : evalC (vec i k) = seed amplitude i k := by
  fin_cases i <;> fin_cases k <;> apply Complex.ext <;>
    norm_num [vec, seed, evalC, evalR, evalQ, root, imag, intC]

theorem val_twist (a b : Fin 2) (z : C) :
    evalC (twist a b z) = ((sgn a * sgn b : ℝ) : ℂ) * evalC z := by
  rw [signs, twist]
  split <;> simp [valC_neg]

theorem val_entry (a b : Label) :
    evalC (entry a b) = overlap (raw amplitude (decode a)) (raw amplitude (decode b)) := by
  rw [raw, raw, masked_overlap]
  simp only [entry, valC_add, val_twist, valC_mul, valC_star, val_vec, walsh, Complex.ofReal_mul]
  ring

theorem val_cube (z : R) : evalR (cube z) = evalR z ^ 3 := by
  rw [cube, valR_mul, valR_mul]
  ring

theorem val_total (a b : Label) :
    evalR (total a b) = ∑ k : Label, evalR (count a b k) := by
  have sm (l : List R) : evalR l.sum = (l.map evalR).sum := by
    induction l with
    | nil => simp [evalR, evalQ]
    | cons h t ih => simp only [List.sum_cons, List.map_cons, valR_add, ih]
  rw [total, sm, List.map_ofFn, List.sum_ofFn]
  rfl

def scale : ℝ := 16 + 8 * Real.sqrt 5

theorem scaling : (5 * Real.sqrt 5) * (normalizer^2)^3 * scale = 1 := by
  have sq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have he : Real.sqrt 5 * (1 + Real.sqrt 5) = amplitude^2 + 3 := by
    rw [amplitude_eq]
    nlinarith
  have hs : scale = (1 + Real.sqrt 5)^3 := by
    unfold scale
    linear_combination -(Real.sqrt 5 + 3) * sq5
  calc
    _ = (normalizer^2)^3 * (Real.sqrt 5 * (1 + Real.sqrt 5))^3 := by
      rw [hs, mul_pow (Real.sqrt 5), show Real.sqrt 5 ^ 3 = 5 * Real.sqrt 5 by
        rw [pow_succ, sq5]]
      ring
    _ = _ := by rw [he, ← mul_pow, normalizer_eq, one_pow]

theorem val_triple (a b k : Label) :
    evalR (mulC (mulC (entry a b) (entry b k)) (entry k a)).1 =
      x standard a b k * scale := by
  have ov (u v : Label) :
      Flow.g standard u v = ((normalizer^2 : ℝ) : ℂ) * evalC (entry u v) := by
    rw [val_entry]
    exact scale_overlap _ _ _
  have product : phase standard a b k =
      (((5 * Real.sqrt 5) * (normalizer^2)^3 : ℝ) : ℂ) *
        evalC (mulC (mulC (entry a b) (entry b k)) (entry k a)) := by
    simp only [phase, ov, valC_mul, Complex.ofReal_mul, Complex.ofReal_pow,
      Complex.ofReal_ofNat]
    ring
  rw [x, product, Complex.re_ofReal_mul, mul_comm, ← mul_assoc, mul_comm scale, scaling,
    one_mul]
  rfl

theorem val_count (a b k : Label) :
    evalR (count a b k) =
      if k ∈ away a b then (x standard a b k)^3 * scale^3 else 0 := by
  rw [count]
  split
  · rename_i h
    have hn : k ∉ away a b := by rcases h with rfl|rfl <;> simp [away]
    rw [if_neg hn]
    simp [evalR, evalQ]
  · rename_i h
    have hm : k ∈ away a b := by
      simp only [not_or] at h
      simp [away, h.1, h.2]
    rw [if_pos hm, val_cube, val_triple, mul_pow]

theorem lhs_value (a b : Label) :
    evalR (total a b) = cubic standard a b * scale^3 := by
  rw [val_total]
  simp only [val_count, ← sum_filter]
  rw [show univ.filter (fun k => k ∈ away a b) = away a b by ext; simp,
    cubic, sum_mul]

theorem rhs_value (a b : Label) :
    evalR (rhs a b) =
      (if (decode a).1 = (decode b).1 then 4*Real.sqrt 5 - 6 else 7*Real.sqrt 5 - 12) *
        scale^3 := by
  rw [rhs, valR_mul, val_cube]
  split <;> norm_num [evalR, evalQ, scale] <;> ring

end
end WalshCheck

open WalshCheck in
private theorem cubic_zero (b : Label) (ab : 0 ≠ b) :
    cubic standard 0 b = if (Walsh.decode 0).1 = (Walsh.decode b).1
      then 4 * Real.sqrt 5 - 6 else 7 * Real.sqrt 5 - 12 := by
  have nz : scale ≠ 0 := by
    unfold scale
    linarith [Real.sqrt_nonneg 5]
  have h := congrArg evalR (tabulate b ab)
  rw [lhs_value, rhs_value] at h
  exact mul_right_cancel₀ (pow_ne_zero 3 nz) h


private def blocks : Subgroup (Equiv.Perm Label) where
  carrier := { σ | σ ∈ standard.symmetryGroup ∧ ∀ a b,
    (Walsh.decode (σ a)).1 = (Walsh.decode (σ b)).1 ↔
      (Walsh.decode a).1 = (Walsh.decode b).1 }
  one_mem' := ⟨standard.symmetryGroup.one_mem, fun _ _ => Iff.rfl⟩
  mul_mem' := by
    rintro σ τ ⟨hs, ps⟩ ⟨ht, pt⟩
    exact ⟨standard.symmetryGroup.mul_mem hs ht, fun a b => (ps (τ a) (τ b)).trans (pt a b)⟩
  inv_mem' := by
    rintro σ ⟨hs, ps⟩
    refine ⟨standard.symmetryGroup.inv_mem hs, ?_⟩
    intro a b
    simpa only [Equiv.Perm.apply_inv_self] using (ps (σ⁻¹ a) (σ⁻¹ b)).symm

private theorem rot_block : Walsh.cycle ∈ blocks :=
  ⟨Walsh.cycle_mem, by decide +kernel⟩

private theorem twist_block : Walsh.switch ∈ blocks :=
  ⟨Walsh.switch_mem, by decide +kernel⟩

private theorem cubic_perm (σ : Equiv.Perm Label) (h : σ ∈ standard.symmetryGroup)
    (a b : Label) : cubic standard a b = cubic standard (σ a) (σ b) := by
  refine sum_bij' (fun k _ => σ k) (fun k _ => σ.symm k) ?_ ?_ ?_ ?_ ?_
  · intro k hk
    simpa [away] using hk
  · intro k hk
    simp [away] at hk ⊢
    exact ⟨fun e => hk.1 (by rw [← e]; simp), fun e => hk.2 (by rw [← e]; simp)⟩
  · intro k _
    exact σ.symm_apply_apply k
  · intro k _
    exact σ.apply_symm_apply k
  · intro k _
    have eq := (standard.equivalentVia_iff_triple standard σ a).mp h b k
    unfold SIC.triple at eq
    rw [x, x, phase, phase, Flow.g, Flow.g, Flow.g, Flow.g, Flow.g, Flow.g, eq]

theorem cubic_standard (a b : Label) (ab : a ≠ b) :
    cubic standard a b = if (Walsh.decode a).1 = (Walsh.decode b).1
      then 4 * Real.sqrt 5 - 6 else 7 * Real.sqrt 5 - 12 := by
  obtain ⟨σ, hs⟩ := Walsh.reaches rot_block twist_block a
  let τ : Equiv.Perm Label := σ.val
  have act : τ 0 = a := hs
  have e : τ (τ.symm b) = b := τ.apply_symm_apply b
  have h0 : 0 ≠ τ.symm b := fun he => ab (act.symm.trans ((congrArg τ he).trans e))
  have raw := cubic_perm τ σ.property.1 0 (τ.symm b)
  rw [act, e, cubic_zero _ h0] at raw
  have block := σ.property.2 0 (τ.symm b)
  change (Walsh.decode (τ 0)).1 = (Walsh.decode (τ (τ.symm b))).1 ↔ _ at block
  rw [act, e] at block
  rw [← raw, if_congr block.symm rfl rfl]

end Sic4.Link

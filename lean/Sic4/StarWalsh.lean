import Sic4.LinkScore

/-! A weighted cubic identity on the standard Walsh configuration. -/

namespace Sic4.Link
open Finset

namespace PeakCheck
open WalshCheck Sic4.Walsh

/-- Twice the cubic expression in the integer coordinates of WalshCheck,
with the common denominator scale cubed. -/
private def term (a b k : Label) : R :=
  if k = a ∨ k = b then 0 else
    if (decode a).1 = (decode k).1 then
      let z := (mulC (mulC (entry a b) (entry b k)) (entry k a)).1
      let d : R := ((16,8),0)
      cube z + cube z + mulR ((1,-1),0) (mulR (mulR d d) z)
    else 0

private def sumRow (a b : Label) : R := (List.ofFn (term a b)).sum

private def target (a b : Label) : R :=
  mulR (cube ((16,8),0))
    (if (decode a).1 = (decode b).1 then ((6,-2),0) else ((-7,3),0))

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
private theorem table : ∀ b : Label, (0 : Label) ≠ b → sumRow 0 b = target 0 b := by
  decide +kernel

noncomputable section

private def row (a b k : Label) : ℝ :=
  if (decode a).1 = (decode k).1 then
    (x standard a b k)^3 - g*x standard a b k
  else 0

private theorem eval_term (a b k : Label) :
    evalR (term a b k) =
      if k ∈ away a b then row a b k * (2*scale^3) else 0 := by
  rw [term]
  split
  · rename_i h
    have hn : k ∉ away a b := by rcases h with rfl|rfl <;> simp [away]
    rw [if_neg hn]
    simp [evalR,evalQ]
  · rename_i h
    have hk : k ∈ away a b := by
      simp only [not_or] at h
      simp [away,h.1,h.2]
    rw [if_pos hk,row]
    split
    · simp only [valR_add,val_cube,valR_mul,val_triple]
      norm_num [evalR,evalQ,g,scale]
      ring
    · simp [evalR,evalQ]

private theorem eval_row (a b : Label) :
    evalR (sumRow a b) = (∑ k ∈ away a b, row a b k) * (2*scale^3) := by
  have sm (l : List R) : evalR l.sum = (l.map evalR).sum := by
    induction l with
    | nil => simp [evalR,evalQ]
    | cons h t ih => simp only [List.sum_cons,List.map_cons,valR_add,ih]
  have e : evalR (sumRow a b) = ∑ k : Label, evalR (term a b k) := by
    rw [sumRow,sm,List.map_ofFn,List.sum_ofFn]
    rfl
  rw [e]
  simp only [eval_term,← sum_filter]
  rw [show univ.filter (fun k => k ∈ away a b) = away a b by ext; simp, sum_mul]

private theorem eval_target (a b : Label) :
    evalR (target a b) =
      (if (decode a).1 = (decode b).1 then 2*(1-g) else g^3-g^2) * (2*scale^3) := by
  have red : g^3-g^2 = 3*g-2 := by linear_combination (g-2)*g_sq
  rw [target,valR_mul,val_cube,red]
  split <;> norm_num [evalR,evalQ,scale,g] <;> ring

theorem at_zero (b : Label) (ab : 0 ≠ b) :
    (∑ k ∈ away 0 b, ((x standard 0 b k)^3 - g*x standard 0 b k) * weight standard 0 k) =
      (2*(1-g) - (g^3-g^2)) * weight standard 0 b +
        (g^3-g^2) * (3*(Real.sqrt 5 - 2)) := by
  have h := congrArg evalR (table b ab)
  rw [eval_row,eval_target] at h
  have nz : scale ≠ 0 := by unfold scale; linarith [Real.sqrt_nonneg 5]
  have r := mul_right_cancel₀ (mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0)
    (pow_ne_zero 3 nz)) h
  calc
    _ = (∑ k ∈ away 0 b, row 0 b k) * (3*(Real.sqrt 5 - 2)) := by
      rw [sum_mul]
      refine sum_congr rfl ?_
      intro k hk
      have ne : (0 : Label) ≠ k := (mem_erase.mp (mem_erase.mp hk).2).1.symm
      rw [weight_standard 0 k ne,row]
      split <;> ring
    _ = _ := by
      rw [r,weight_standard 0 b ab]
      split <;> ring

end
end PeakCheck

theorem standard_peak (a b : Label) (ab : a ≠ b) :
    (∑ k ∈ away a b, ((x standard a b k)^3 - g*x standard a b k) * weight standard a k) =
      (2*(1-g) - (g^3-g^2)) * weight standard a b +
        (g^3-g^2) * (3*(Real.sqrt 5 - 2)) := by
  obtain ⟨σ,hs⟩ := Walsh.reaches Walsh.cycle_mem Walsh.switch_mem a
  let τ : Equiv.Perm Label := σ.val
  have act : τ 0 = a := hs
  have eq : standard.EquivalentVia standard τ := σ.property
  have e : τ (τ.symm b) = b := τ.apply_symm_apply b
  have h0 : 0 ≠ τ.symm b := fun he => ab (act.symm.trans ((congrArg τ he).trans e))
  have p := PeakCheck.at_zero (τ.symm b) h0
  rw [weight_transfer eq 0 (τ.symm b),act,e] at p
  refine Eq.trans ?_ p
  symm
  refine sum_bij' (fun k _ => τ k) (fun k _ => τ.symm k) ?_ ?_ ?_ ?_ ?_
  · intro k hk
    have h' : τ k ∈ away (τ 0) (τ (τ.symm b)) := by
      simpa only [away,mem_erase,mem_univ,τ.injective.ne_iff] using hk
    rwa [act,e] at h'
  · intro k hk
    have eq' : τ.symm a = 0 := by rw [← act, τ.symm_apply_apply]
    have h' : τ.symm k ∈ away (τ.symm a) (τ.symm b) := by simpa [away] using hk
    rwa [eq'] at h'
  · intro k _
    exact τ.symm_apply_apply k
  · intro k _
    exact τ.apply_symm_apply k
  · intro k _
    rw [transfer eq 0 (τ.symm b) k, weight_transfer eq 0 k,act,e]

end Sic4.Link

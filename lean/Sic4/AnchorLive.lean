import Sic4.AnchorBridge

/-! The two edge weights use just the empty diagram and four directed
cubic diagrams. Pairing with the empty row detects a nonzero edge
without counting the multiplicity of any ordered triple. -/
noncomputable section
namespace Sic4.Anchor
open Finset Link

set_option maxHeartbeats 1500000
set_option maxRecDepth 3500

/-- Positions in the zero-charge list, independent of the SIC. -/
structure RowIds (n : ℕ) where
  one : Fin n
  ab : Fin n
  ba : Fin n
  bc : Fin n
  cb : Fin n

variable {n : ℕ} {I J : Type} {S : SIC} {r : RowIds n}
  {F F₀ : Matrix (Fin n) I ℂ} {lab : I → Triple}

structure HasRows (S : SIC) (r : RowIds n) (F : Matrix (Fin n) I ℂ)
    (lab : I → Triple) : Prop where
  one : ∀ p, F r.one p = 1
  ab : ∀ p, F r.ab p = phi S (lab p).a (lab p).b
  ba : ∀ p, F r.ba p = phi S (lab p).b (lab p).a
  bc : ∀ p, F r.bc p = phi S (lab p).b (lab p).c
  cb : ∀ p, F r.cb p = phi S (lab p).c (lab p).b

theorem HasRows.reindex (h : HasRows S r F lab) (f : J → I) :
    HasRows S r (F.submatrix id f) (lab ∘ f) :=
  ⟨fun j => h.one (f j), fun j => h.ab (f j), fun j => h.ba (f j),
   fun j => h.bc (f j), fun j => h.cb (f j)⟩

private def coeffs (i j k l : Fin n) : ℝ :=
  (if i = l then 8 * Real.sqrt 5 - 12 else 0) -
  (if j = l then 1 / 8 else 0) - (if k = l then 1 / 8 else 0)

private theorem extract (v : Fin n → ℂ) (i j k : Fin n)
    (a b : Label) (ab : a ≠ b) (hi : v i = 1)
    (hj : v j = phi S a b) (hk : v k = phi S b a) :
    (∑ l, (coeffs i j k l : ℂ) * v l) = weight S a b := by
  simp only [coeffs, Complex.ofReal_sub, apply_ite Complex.ofReal, Complex.ofReal_zero,
    sub_mul, sum_sub_distrib, ite_mul, zero_mul, sum_ite_eq, mem_univ, if_true]
  rw [hi, hj, hk, weight_eq _ _ _ ab]
  push_cast
  ring

theorem HasRows.weight_ab (h : HasRows S r F lab) (p : I) :
    (∑ l, (coeffs r.one r.ab r.ba l : ℂ) * F l p) = weight S (lab p).a (lab p).b :=
  extract (fun i => F i p) _ _ _ _ _ (lab p).ab (h.one p) (h.ab p) (h.ba p)

theorem HasRows.weight_bc (h : HasRows S r F lab) (p : I) :
    (∑ l, (coeffs r.one r.bc r.cb l : ℂ) * F l p) = weight S (lab p).b (lab p).c :=
  extract (fun i => F i p) _ _ _ _ _ (lab p).bc (h.one p) (h.bc p) (h.cb p)

variable {t : Table n} {R : Reps} {idx : Samples → Triple}

theorem HasRows.left (h : HasRows S r t.actual idx)
    (hr : HasRows standard r t.reps R) (p : Samples) :
    RowValue t p (weight S (idx p).a (idx p).b)
      (fun j => weight standard (R j).a (R j).b) :=
  ⟨_, h.weight_ab p, hr.weight_ab⟩

theorem HasRows.right (h : HasRows S r t.actual idx)
    (hr : HasRows standard r t.reps R) (p : Samples) :
    RowValue t p (weight S (idx p).b (idx p).c)
      (fun j => weight standard (R j).b (R j).c) :=
  ⟨_, h.weight_bc p, hr.weight_bc⟩

variable [Fintype I]

private theorem weighted_sum (h : HasRows S r F lab) :
    (∑ p, weight S (lab p).a (lab p).b) =
      ∑ l, coeffs r.one r.ab r.ba l * realGram F l r.one := by
  simp only [realGram, h.one, star_one, mul_one, mul_sum]
  rw [sum_comm (s := univ) (t := univ)]
  refine sum_congr rfl fun p _ => ?_
  have eq := congrArg Complex.re (h.weight_ab p)
  simpa only [Complex.re_sum, Complex.re_ofReal_mul, Complex.ofReal_re] using eq.symm

/-- Gram equality alone preserves the total of the sampled edge weights. -/
theorem HasRows.sum_eq (h : HasRows S r F lab) (h₀ : HasRows standard r F₀ lab)
    (gram : realGram F = realGram F₀) :
    (∑ p, weight S (lab p).a (lab p).b) =
      ∑ p, weight standard (lab p).a (lab p).b := by
  rw [weighted_sum h, weighted_sum h₀, gram]

/-- Every sample may be repeated arbitrarily often provided the reference
and input use the same enumeration and it reaches all triples. -/
theorem HasRows.supported (h : HasRows S r F lab) (h₀ : HasRows standard r F₀ lab)
    (surj : Function.Surjective lab) (gram : realGram F = realGram F₀) :
    Link.supported (weight S) := by
  have large : 2 < Real.sqrt 5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have pos : 0 < 3 * (Real.sqrt 5 - 2) := mul_pos (by norm_num) (sub_pos.mpr large)
  have nn (p : I) (_ : p ∈ univ) : 0 ≤ weight standard (lab p).a (lab p).b := by
    rw [weight_standard _ _ (lab p).ab]
    exact ite_nonneg pos.le le_rfl
  obtain ⟨p,hp⟩ := surj ⟨0,1,2,by decide,by decide,by decide⟩
  have hit : 0 < weight standard (lab p).a (lab p).b := by
    rw [hp,weight_standard _ _ (by decide),if_pos (by decide)]
    exact pos
  have live := sum_pos' nn ⟨p, mem_univ p, hit⟩
  rw [← h.sum_eq h₀ gram] at live
  by_contra absent
  apply live.ne'
  exact sum_eq_zero fun j _ => by
    by_contra nz
    exact absent ⟨_,_,(lab j).ab,nz⟩

end Sic4.Anchor

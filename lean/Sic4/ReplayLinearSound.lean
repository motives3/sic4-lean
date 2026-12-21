import Sic4.ReplayLinearDigits

/-!
# Soundness of packed row identities

Each packed equation has a bound on the sum of absolute coefficients
before cancellation. Reading powers of the base from right to left
then proves every coefficient is zero over the integers.
-/

namespace Sic4.Anchor.Replay.Linear
open Elim Finset
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

private def base : ℤ := 2^62
private def finger (r : Sparse ℕ) : ℤ :=
  (r.map (fun p => p.2 * base ^ p.1)).sum
private def weight (r : Sparse ℕ) : ℕ :=
  (r.map (fun p => p.2.natAbs)).sum

private theorem abs_coeff (r : Sparse ℕ) (g : ℕ) :
    |coefficient r g| ≤ (weight r : ℤ) := by
  induction r with
  | nil => simp [coefficient,weight]
  | cons p r ih =>
    change |(if p.1 = g then p.2 else 0) + coefficient r g| ≤
      ((p.2.natAbs + weight r : ℕ) : ℤ)
    rw [Nat.cast_add,Int.natCast_natAbs]
    refine (abs_add_le ..).trans (add_le_add ?_ ih)
    split <;> simp [abs_nonneg]

private theorem regroup (r : Sparse ℕ) (t : Finset ℕ) (h : ∀ p ∈ r, p.1 ∈ t) :
    finger r = ∑ g ∈ t, coefficient r g * base^g := by
  induction r with
  | nil => simp [finger,coefficient]
  | cons p r ih =>
    have hp := h p (List.mem_cons_self ..)
    have hr := ih fun q hq => h q (List.mem_cons_of_mem _ hq)
    change p.2 * base^p.1 + finger r = _
    rw [hr]
    simp [coefficient,add_mul,sum_add_distrib,ite_mul,hp]

private theorem digits_zero (n : ℕ) (f : ℕ → ℤ)
    (hf : ∀ j, |f j| < base)
    (h : ∑ j ∈ range n, f j * base^j = 0) :
    ∀ j < n, f j = 0 := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    let t := ∑ j ∈ range n, f (j+1) * base^j
    have e : t * base + f 0 = 0 := by
      rw [sum_range_succ'] at h
      simpa only [t, sum_mul, pow_succ, mul_assoc, pow_zero, mul_one] using h
    have z : f 0 = 0 := by
      refine Int.eq_zero_of_abs_lt_dvd ⟨-t, ?_⟩ (hf 0)
      rw [mul_neg, mul_comm base]
      omega
    rw [z,add_zero] at e
    have ht : t = 0 := (mul_eq_zero.mp e).resolve_right (by decide)
    rintro (_|j) hj
    · exact z
    · exact ih (fun i => f (i+1)) (fun i => hf _) ht j (Nat.lt_of_succ_lt_succ hj)

private theorem unpack (r : Sparse ℕ) (hf : finger r = 0) (hw : weight r < 2^62)
    (x : ℕ → ℝ) : value x r = 0 := by
  let t := (r.map Prod.fst).toFinset
  let n := t.sup id + 1
  have hn (p : ℕ × ℤ) (hp : p ∈ r) : p.1 ∈ range n := by
    have hm : p.1 ∈ t := List.mem_toFinset.mpr (List.mem_map.mpr ⟨p,hp,rfl⟩)
    exact mem_range.mpr (Nat.lt_succ_of_le (le_sup (f := id) hm))
  rw [regroup _ _ hn] at hf
  have hz := digits_zero n (coefficient r) (fun j => (abs_coeff r j).trans_lt
    (by unfold base; exact_mod_cast hw)) hf
  rw [gather x r _ hn]
  exact sum_eq_zero fun j hj => by rw [hz j (mem_range.mp hj), Int.cast_zero, zero_mul]

def Rep (x : ℕ → ℝ) (s : Score) (v : ℝ) : Prop :=
  ∃ r : Sparse ℕ, finger r = s.code ∧ weight r = s.mass ∧ value x r = v

variable {x : ℕ → ℝ} {a b : Score} {u v : ℝ}

theorem Rep.check (h : Rep x a u) (ok : clean a = true) : u = 0 := by
  obtain ⟨r,hf,hw,rfl⟩ := h
  obtain ⟨hz,hm⟩ := Bool.and_eq_true_iff.mp ok
  exact unpack r (hf.trans (eq_of_beq hz)) (hw.trans_lt (of_decide_eq_true hm)) x

theorem rep_zero (x : ℕ → ℝ) : Rep x zero 0 :=
  ⟨[], by simp [finger,zero], by simp [weight,zero], by simp [value]⟩

theorem rep_atom (x : ℕ → ℝ) (k : ℕ) (v : ℤ) :
    Rep x (atom k v) ((v:ℝ) * x k) := by
  refine ⟨[(k,v)],?_,?_,?_⟩
  · simp [finger,atom,Int.shiftLeft_eq,pow_mul,base]
  · simp [weight,atom]
  · simp [value]

theorem Rep.plus (ha : Rep x a u) (hb : Rep x b v) :
    Rep x (Linear.plus a b) (u+v) := by
  obtain ⟨r,hf,hw,rfl⟩ := ha
  obtain ⟨s,hg,hz,rfl⟩ := hb
  refine ⟨r ++ s, ?_, ?_, value_append ..⟩
  · change finger _ = a.code + b.code
    rw [← hf, ← hg]
    simp [finger]
  · change weight _ = a.mass + b.mass
    rw [← hw, ← hz]
    simp [weight]

theorem Rep.times (ha : Rep x a u) (m : ℤ) : Rep x (Linear.times m a) (m*u) := by
  obtain ⟨r,hf,hw,rfl⟩ := ha
  refine ⟨scale m r, ?_, ?_, value_scale ..⟩
  · change finger _ = m * a.code
    rw [← hf]
    clear hf hw
    induction r with
    | nil => simp [scale,finger]
    | cons p r ih =>
      change m * p.2 * base^p.1 + finger (scale m r) = m * (p.2 * base^p.1 + finger r)
      rw [ih,mul_add,mul_assoc]
  · change weight _ = m.natAbs * a.mass
    rw [← hw]
    clear hf hw
    induction r with
    | nil => simp [scale,weight]
    | cons p r ih =>
      change (m*p.2).natAbs + weight (scale m r) = m.natAbs * (p.2.natAbs + weight r)
      rw [ih,Nat.mul_add,Int.natAbs_mul]

private theorem pack_eq (n z p : ℕ) :
    finger (terms n z p) = (packTerms n z).code * base^p ∧
    weight (terms n z p) = (packTerms n z).mass := by
  induction n generalizing z p with
  | zero => simp [finger,weight,packTerms,zero,terms]
  | succ n ih =>
    obtain ⟨h,g⟩ := ih (z >>> 56) (p + z % 8192)
    constructor
    · change signed (z >>> 13) * base^(p + z % 8192) +
        finger (terms n (z >>> 56) (p + z % 8192)) = _
      rw [h,← add_mul,packTerms]
      simp only [Int.shiftLeft_eq,pow_mul,base,pow_add]
      ring
    · change (signed (z >>> 13)).natAbs + weight (terms n (z >>> 56) (p + z % 8192)) = _
      rw [g, packTerms]

theorem rep_pack (x : ℕ → ℝ) (z : ℕ) : Rep x (pack z) (value x (sparse z)) := by
  obtain ⟨h,g⟩ := pack_eq (z % 2048) (z >>> 11) 0
  rw [pow_zero,mul_one] at h
  exact ⟨sparse z,h,g,rfl⟩

theorem original_value (x : ℕ → ℝ) (z : ℕ) :
    value x (original z) = value (x ∘ graphID) (sparse z) := by
  simp [value, original, Function.comp_def]

end Sic4.Anchor.Replay.Linear

import Sic4.AnchorRank

/-! A zero test for small coefficients of the Walsh order. Multiply by
the conjugate in each quadratic extension, ending with an ordinary
integer. The modulus may be composite. -/
namespace Sic4.Anchor
open Link.WalshCheck

set_option maxHeartbeats 1500000
set_option maxRecDepth 3500
set_option exponentiation.threshold 1200

def smallQ (a : Q) : Prop := |a.1| ≤ (2:ℤ)^90 ∧ |a.2| ≤ (2:ℤ)^90
def smallR (a : R) : Prop := smallQ a.1 ∧ smallQ a.2
def smallC (a : C) : Prop := smallR a.1 ∧ smallR a.2

instance (a : Q) : Decidable (smallQ a) := by unfold smallQ; infer_instance
instance (a : R) : Decidable (smallR a) := by unfold smallR; infer_instance
instance (a : C) : Decidable (smallC a) := by unfold smallC; infer_instance

private def normC (x : C) : R := mulR x.1 x.1 + mulR x.2 x.2
private def normR (x : R) : Q := mulQ x.1 x.1 - mulQ (2,1) (mulQ x.2 x.2)
private def normQ (x : Q) : ℤ := x.1 * x.1 - 5*x.2*x.2

private theorem eqC (x : C) :
    mulC x (conjC x) = (normC x,0) := by
  ext <;> simp [mulC,conjC,mulR,mulQ,normC] <;> ring

private theorem eqR (x : R) :
    mulC (x,0) ((x.1,-x.2),0) = ((normR x,0),0) := by
  ext <;> simp [mulC,mulR,mulQ,normR] <;> ring

private theorem eqQ (x : Q) :
    mulC ((x,0),0) (((x.1,-x.2),0),0) = intC (normQ x) := by
  ext <;> simp [mulC,mulR,mulQ,normQ,intC] <;> ring

private theorem mul_eq_zero {x y : C} (h : mulC x y = 0) : x = 0 ∨ y = 0 := by
  have z : evalC 0 = 0 := by apply Complex.ext <;> simp [evalC,evalR,evalQ]
  have e : evalC x * evalC y = 0 := by rw [← valC_mul,h,z]
  rcases _root_.mul_eq_zero.mp e with h|h
  · exact Or.inl (walsh_eval_injective (h.trans z.symm))
  · exact Or.inr (walsh_eval_injective (h.trans z.symm))

private theorem norm_zero (x : C) (h : normQ (normR (normC x)) = 0) : x = 0 := by
  have q : mulC ((normR (normC x),0),0)
      ((((normR (normC x)).1,-(normR (normC x)).2),0),0) = 0 := by
    rw [eqQ,h]
    rfl
  have r : normR (normC x) = 0 := by
    rcases mul_eq_zero q with l|l
    · exact congrArg (fun z : C => z.1.1) l
    · apply Prod.ext
      · exact congrArg (fun z : C => z.1.1.1) l
      · exact neg_eq_zero.mp (congrArg (fun z : C => z.1.1.2) l)
  have e : mulC (normC x,0) (((normC x).1,-(normC x).2),0) = 0 := by
    rw [eqR,r]
    rfl
  have c : normC x = 0 := by
    rcases mul_eq_zero e with l|l
    · exact congrArg (fun z : C => z.1) l
    · apply Prod.ext
      · exact congrArg (fun z : C => z.1.1) l
      · exact neg_eq_zero.mp (congrArg (fun z : C => z.1.2) l)
  have d : mulC x (conjC x) = 0 := by rw [eqC,c]; rfl
  rcases mul_eq_zero d with l|l
  · exact l
  · have l1 := congrArg (fun z : C => z.1) l
    have l2 := congrArg (fun z : C => z.2) l
    exact Prod.ext l1 (neg_eq_zero.mp l2)

private def bound (a : Q) (m : ℤ) := |a.1| ≤ m ∧ |a.2| ≤ m

private theorem bound_add {a b : Q} {m n : ℤ} (ha : bound a m) (hb : bound b n) :
    bound (a+b) (m+n) :=
  ⟨(abs_add_le _ _).trans (add_le_add ha.1 hb.1),
    (abs_add_le _ _).trans (add_le_add ha.2 hb.2)⟩

private theorem bound_sub {a b : Q} {m n : ℤ} (ha : bound a m) (hb : bound b n) :
    bound (a-b) (m+n) :=
  ⟨(abs_sub _ _).trans (add_le_add ha.1 hb.1),
    (abs_sub _ _).trans (add_le_add ha.2 hb.2)⟩

private theorem bound_mul {a b : Q} {m n : ℤ} (ha : bound a m) (hb : bound b n) :
    bound (mulQ a b) (6*(m*n)) := by
  have prod {u v : ℤ} (hu : |u| ≤ m) (hv : |v| ≤ n) : |u*v| ≤ m*n :=
    (abs_mul u v).le.trans (mul_le_mul hu hv (abs_nonneg _) ((abs_nonneg _).trans hu))
  have mn : 0 ≤ m*n := mul_nonneg ((abs_nonneg _).trans ha.1) ((abs_nonneg _).trans hb.1)
  unfold bound mulQ
  dsimp only
  constructor
  · apply (abs_add_le _ _).trans
    rw [mul_assoc,abs_mul (5:ℤ),abs_of_pos (by decide : (0 : ℤ) < 5)]
    linarith only [prod ha.1 hb.1,prod ha.2 hb.2]
  · apply (abs_add_le _ _).trans
    linarith only [mn,prod ha.2 hb.1,prod ha.1 hb.2]

private theorem bound_mono {a : Q} {m n : ℤ} (h : bound a m) (le : m ≤ n) :
    bound a n := ⟨h.1.trans le,h.2.trans le⟩

private theorem normC_bound {x : C} (s : smallC x) :
    bound (normC x).1 (2^188) ∧ bound (normC x).2 (2^188) := by
  have u {v : R} (h : smallR v) :
      bound (mulR v v).1 (2^187) ∧ bound (mulR v v).2 (2^187) := by
    have hu : bound v.1 (2^90) := h.1
    have hv : bound v.2 (2^90) := h.2
    exact ⟨bound_mono (bound_add (bound_mul hu hu)
        (bound_mul (show bound (2,1) 2 by unfold bound; decide) (bound_mul hv hv))) (by decide +kernel),
      bound_mono (bound_add (bound_mul hu hv) (bound_mul hv hu)) (by decide +kernel)⟩
  exact ⟨bound_mono (bound_add (u s.1).1 (u s.2).1) (by decide +kernel),
    bound_mono (bound_add (u s.1).2 (u s.2).2) (by decide +kernel)⟩

private theorem norm_bound {x : C} (s : smallC x) :
    |normQ (normR (normC x))| < (2 : ℤ)^1020 := by
  obtain ⟨u,v⟩ := normC_bound s
  have b : bound (normR (normC x)) (2^383) :=
    bound_mono (bound_sub (bound_mul u u)
      (bound_mul (show bound (2,1) 2 by unfold bound; decide) (bound_mul v v))) (by decide +kernel)
  let a := normR (normC x)
  have e : normQ a = (mulQ a (a.1,-a.2)).1 := by simp [normQ,mulQ,sub_eq_add_neg]
  have d : bound (a.1,-a.2) (2^383) := ⟨b.1, by simpa [abs_neg] using b.2⟩
  rw [e]
  exact (bound_mul b d).1.trans_lt (by decide +kernel)

/-- A modular zero on an input with bounded Walsh coefficients implies
an exact zero. No field or primality hypothesis on M is needed. -/
theorem small_injective {M : ℕ} (hm : 2^1020 ≤ M) (f : C → ZMod M)
    (hInt : ∀ n : ℤ, f (intC n) = n)
    (hMul : ∀ x y, f (mulC x y) = f x * f y)
    {x : C} (s : smallC x) (h : f x = 0) : x = 0 := by
  let N := normQ (normR (normC x))
  have nf : (N : ZMod M) = 0 := by
    unfold N
    rw [← hInt,← eqQ,hMul,← eqR,hMul,← eqC,hMul,h,zero_mul,zero_mul,zero_mul]
  have dvd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp nf
  apply norm_zero
  apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs dvd
  rw [Int.natAbs_natCast,← Nat.cast_lt (α := ℤ),Int.natCast_natAbs]
  exact (norm_bound s).trans_le (by exact_mod_cast hm)

end Sic4.Anchor

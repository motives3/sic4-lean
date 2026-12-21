import Sic4.DyadicBinaryGraph

/-! The two possible contact profiles in a binary component. -/
namespace Sic4.Dyadic

variable {R F K : Type} [CommRing R] [IsDomain R] [NeZero (2:R)]
  [Field F] [CharP F 2] [Field K] [CharZero K]

/-- At a neighbor of either endpoint of a fixed binary edge, the contacts
with the first endpoint have either the original pair of residue lists or
two constant lists. The same binary scalar selects both orientations. -/
theorem five_contacts (φ : R →+* F) (ker : ∀ x, φ x = 0 → (2:R) ∣ x)
    (units : ∀ z, φ z ≠ 0 → IsUnit z) (f : R →+* K) (inj : Function.Injective f)
    (T : Matrix (Fin 16) (Fin 16) K) (q : K) (sq : q ^ 2 = 5)
    (rank : T.rank ≤ 4) (diag : ∀ i, T i i = q)
    (opp : ∀ i j, i ≠ j → T i j * T j i = 1)
    (i j : Fin 16) (ij : i ≠ j) (y z : Fin 16 → R) (u v : R)
    (hy : ∀ x, f (y x) = edge T q i j x) (hz : ∀ x, f (z x) = edge T q j i x)
    (by' : BinaryValues φ y u) (bz : BinaryValues φ z v)
    (inv : ∀ x, φ (y x) * φ (z x) = 1)
    (k : Fin 16) (ki : k ≠ i) (hk : Binary φ f T q i k ∨ Binary φ f T q j k) :
    φ (y k) = 1 ∧ φ (z k) = 1 ∧
    ∃ (a b : Fin 16 → R) (e : F), e^2 = e ∧ (k = j → e = 1) ∧
      (∀ x, f (a x) = edge T q k i x) ∧ (∀ x, f (b x) = edge T q i k x) ∧
      (∀ x, φ (a x) - 1 = (φ (z x) - 1)*e) ∧
      (∀ x, φ (b x) - 1 = (φ (y x) - 1)*e) := by
  have endpoint_one (r s : Fin 16) (rs : r ≠ s) (b : Fin 16 → R) (d : R)
      (hb : ∀ x, f (b x) = edge T q r s x) (bin : BinaryValues φ b d) : φ (b s) = 1 := by
    obtain ⟨_,_,_,_,_,_,_,hs,_,vals,_⟩ :=
      binary_lifts φ ker units f inj T q sq diag opp r s rs b d hb bin
    exact (vals s).mp hs
  have other (y1 : φ (y k) = 1) : φ (z k) = 1 := by
    simpa only [y1, one_mul] using inv k
  by_cases kj : k = j
  · subst k
    have y1 := endpoint_one i j ij y u hy by'
    exact ⟨y1, other y1, z, y, 1, one_pow _, fun _ => rfl, hz, hy,
      fun x => (mul_one _).symm, fun x => (mul_one _).symm⟩
  rcases hk with ik | jk
  · obtain ⟨_, b, d, hb, bin⟩ := ik
    obtain ⟨a, c, ha, ain, ba⟩ := binary_reverse φ units f T q sq diag opp i k ki.symm b d hb bin
    obtain ⟨_, ay, _⟩ := binary_incidence φ ker units f inj T q sq rank diag opp
      k i j ki ij kj a y c u ha hy ain by'
    have pair (l m n : F) (lm : l*m = 1) (mn : m*n = 1) : l = n := by
      calc
        l = l * (m*n) := by rw [mn, mul_one]
        _ = n := by rw [← mul_assoc, lm, one_mul]
    have byx (x) := pair _ _ _ (ba x) (ay x)
    have az (x) := pair _ _ _ (ay x) (inv x)
    have y1 : φ (y k) = 1 := by rw [← byx k, endpoint_one i k ki.symm b d hb bin]
    refine ⟨y1, other y1, a, b, 1, one_pow _, fun _ => rfl, ha, hb, ?_, ?_⟩
    · intro x
      rw [az, mul_one]
    · intro x
      rw [byx, mul_one]
  · obtain ⟨_, w, d, hw, win⟩ := jk
    obtain ⟨t, c, ht, tin, _⟩ := binary_reverse φ units f T q sq diag opp j k (Ne.symm kj) w d hw win
    obtain ⟨_, yw, first, _⟩ := binary_incidence φ ker units f inj T q sq rank diag opp
      i j k ij (Ne.symm kj) ki.symm y w u d hy hw by' win
    obtain ⟨_, _, second, _⟩ := binary_incidence φ ker units f inj T q sq rank diag opp
      k j i kj ij.symm ki t z c v ht hz tin bz
    have y1 : φ (y k) = 1 := by
      simpa only [endpoint_one j k (Ne.symm kj) w d hw win, mul_one] using yw k
    choose a ha aa using first
    choose b hb bb using second
    refine ⟨y1, other y1, a, b, 0, zero_pow (by decide), fun h => (kj h).elim, ha, hb, ?_, ?_⟩
    · intro x
      rw [aa, sub_self, mul_zero]
    · intro x
      rw [bb, sub_self, mul_zero]

end Sic4.Dyadic

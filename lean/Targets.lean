import Sic4.ReplayFrontier
import Sic4.AnchorMeasureRemaining
import Sic4.AnchorDiagonal
import Sic4.AnchorBridge
import Sic4.AnchorRange
import Sic4.StarRational
import Sic4.StarLocal
import Sic4.StarObstruction
import Sic4.LinkScore
import Sic4.FlowCut
import Sic4.FlowRange
import Sic4.FlowLocal
import Sic4.FiveRecognition
import Sic4.SixTen
import Sic4.Equiangular
import Sic4.DyadicProfile
import Mathlib.LinearAlgebra.Matrix.Rank

/-! Working statements. The propositions defined below are goals.
Every implication is stated with its input visible. -/
namespace Sic4.Working
open Matrix
open scoped Matrix

/-- Global goal, with no group action and no prescribed common angle. -/
def Unrestricted : Prop :=
  ∀ (v : Fin 16 → Fin 4 → ℂ) (c : ℝ),
    (∀ i, overlap (v i) (v i) = 1) →
    (∀ i j, i ≠ j → Complex.normSq (overlap (v i) (v j)) = c) →
    (∀ i j, i ≠ j → ∀ z : ℂ, v j ≠ z • v i) →
    c = 1/5 ∧ ∃ (σ : Equiv.Perm Label) (U : Mat), Uᴴ * U = 1 ∧
      ∀ i, ∃ z : ℂ, Complex.normSq z = 1 ∧ U *ᵥ v i = z • standard.v (σ i)

/-- It suffices to classify all bundled SICs. This lemma does not classify them. -/
theorem of_classification (h : ∀ S : SIC, S.IsStandard) : Unrestricted := by
  intro v c unit ang dist
  have hc := distinct_angle v c unit ang dist
  exact ⟨hc, h ⟨v,unit,fun i j e => (ang i j e).trans hc⟩⟩

abbrev Weights := Label → Label → ℤ

/-- Local arithmetic target stated entirely in the original field.
The weight replaces the negative valuation on nonzero elements only. -/
def LargeCycle (w : Weights) : Prop :=
  (∃ i j k, 3 ≤ w i j + w j k + w k i) ∨
  (∃ i j k l, 4 ≤ w i j + w j k + w k l + w l i)

def DyadicSlope : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (q : K) (T : Matrix Label Label K)
    (w : K → ℤ), q^2 = 5 → T.rank ≤ 4 →
    (∀ i, T i i = q) → (∀ i j, i ≠ j → T i j * T j i = 1) →
    (∀ x y, x ≠ 0 → y ≠ 0 → w (x*y) = w x + w y) →
    (∀ x y, x ≠ 0 → y ≠ 0 → x + y ≠ 0 → w (x+y) ≤ max (w x) (w y)) →
    w 2 = -1 → LargeCycle (fun i j => w (T i j))

/-- A chord turns the four-cycle alternative into the desired triangle.
The inequality is integral. No ordering of the labels is assumed. -/
theorem triangle_of_large_cycle (w : Weights) (skew : ∀ i j, w i j + w j i = 0)
    (cycle : LargeCycle w) :
    ∃ i j k, i ≠ j ∧ j ≠ k ∧ k ≠ i ∧ 2 ≤ w i j + w j k + w k i := by
  have endgame (i j k : Label) (v : 2 ≤ w i j + w j k + w k i) :
      i ≠ j ∧ j ≠ k ∧ k ≠ i ∧ 2 ≤ w i j + w j k + w k i := by
    refine ⟨?_,?_,?_,v⟩
    · rintro rfl
      have := skew i i
      have := skew i k
      omega
    · rintro rfl
      have := skew j j
      have := skew i j
      omega
    · rintro rfl
      have := skew k k
      have := skew k j
      omega
  rcases cycle with ⟨i,j,k,h⟩ | ⟨i,j,k,l,h⟩
  · exact ⟨i,j,k,endgame i j k (by omega)⟩
  by_cases a : 2 ≤ w i j + w j k + w k i
  · exact ⟨i,j,k,endgame i j k a⟩
  have := skew k i
  exact ⟨i,k,l,endgame i k l (by omega)⟩

private theorem weight_data
    (K : Type) [Field K] [CharZero K] (q : K) (T : Matrix Label Label K)
    (w : K → ℤ) (sq : q^2 = 5)
    (diag : ∀ i, T i i = q) (opp : ∀ i j, i ≠ j → T i j * T j i = 1)
    (mul : ∀ x y, x ≠ 0 → y ≠ 0 → w (x*y) = w x + w y)
    (add : ∀ x y, x ≠ 0 → y ≠ 0 → x + y ≠ 0 → w (x+y) ≤ max (w x) (w y))
    (two : w 2 = -1) :
    (∀ i j, T i j ≠ 0) ∧ (∀ i j, w (T i j) + w (T j i) = 0) := by
  have one : w 1 = 0 := by
    have e := mul 1 1 one_ne_zero one_ne_zero
    rw [one_mul] at e
    omega
  have q0 : q ≠ 0 := by
    intro h
    rw [h] at sq
    norm_num at sq
  have qval : w q = 0 := by
    have notwo : (2 : K) ≠ 0 := by norm_num
    have four : w 4 = -2 := by
      have e := mul 2 2 notwo notwo
      rw [show (2 : K) * 2 = 4 by norm_num,two] at e
      exact e
    have e1 := add 4 1 (by norm_num) one_ne_zero (by norm_num)
    have e2 := add 5 (-4) (by norm_num) (by norm_num) (by norm_num)
    have n4 := mul (-4) (-4) (by norm_num) (by norm_num)
    have p4 := mul 4 4 (by norm_num) (by norm_num)
    rw [neg_mul_neg] at n4
    rw [show (4 : K) + 1 = 5 by norm_num] at e1
    rw [show (5 : K) + -4 = 1 by norm_num] at e2
    have z := mul q q q0 q0
    rw [← pow_two,sq] at z
    omega
  have nz (i j) : T i j ≠ 0 := by
    by_cases h : i = j
    · rw [h,diag]; exact q0
    exact left_ne_zero_of_mul_eq_one (opp i j h)
  let W : Weights := fun i j => w (T i j)
  have sk (i j) : W i j + W j i = 0 := by
    by_cases h : i = j
    · simp [W,h,diag,qval]
    dsimp [W]
    rw [← mul _ _ (nz i j) (nz j i),opp _ _ h,one]
  exact ⟨nz,sk⟩

/-- The arithmetic consequence of the proposed slope bound, from the matrix
normalization. In the first conclusion the triangle may depend on the place.
The second conclusion allows an arbitrary prescribed mark. -/
theorem phases_from_slope (lower : DyadicSlope)
    (K : Type) [Field K] [CharZero K] (q : K) (T : Matrix Label Label K)
    (w : K → ℤ) (sq : q^2 = 5) (rank : T.rank ≤ 4)
    (diag : ∀ i, T i i = q) (opp : ∀ i j, i ≠ j → T i j * T j i = 1)
    (mul : ∀ x y, x ≠ 0 → y ≠ 0 → w (x*y) = w x + w y)
    (add : ∀ x y, x ≠ 0 → y ≠ 0 → x + y ≠ 0 → w (x+y) ≤ max (w x) (w y))
    (two : w 2 = -1) :
    (∃ i j k, i ≠ j ∧ j ≠ k ∧ k ≠ i ∧ 2 ≤ w (T i j * T j k * T k i)) ∧
    (∀ a, ∃ i j, a ≠ i ∧ i ≠ j ∧ j ≠ a ∧ 1 ≤ w (T a i * T i j * T j a)) := by
  let W : Weights := fun i j => w (T i j)
  obtain ⟨nz,sk⟩ := weight_data K q T w sq diag opp mul add two
  change ∀ i j, W i j + W j i = 0 at sk
  obtain ⟨i,j,k,a,b,c,h⟩ := triangle_of_large_cycle W sk (lower K q T w sq rank diag opp mul add two)
  have tr (x y z) : w (T x y * T y z * T z x) = W x y + W y z + W z x := by
    rw [mul _ _ (mul_ne_zero (nz x y) (nz y z)) (nz z x),mul _ _ (nz x y) (nz y z)]
  refine ⟨⟨i,j,k,a,b,c,by rw [tr]; exact h⟩, ?_⟩
  intro m
  have get (x y) (s : 1 ≤ W m x + W x y + W y m) :
      m ≠ x ∧ x ≠ y ∧ y ≠ m ∧ 1 ≤ w (T m x * T x y * T y m) := by
    rw [tr]
    refine ⟨?_,?_,?_,s⟩
    · rintro rfl
      have := sk m m
      have := sk m y
      omega
    · rintro rfl
      have := sk x x
      have := sk m x
      omega
    · rintro rfl
      have := sk y y
      have := sk y x
      omega
  by_cases u : 1 ≤ W m i + W i j + W j m
  · exact ⟨i,j,get i j u⟩
  by_cases v : 1 ≤ W m j + W j k + W k m
  · exact ⟨j,k,get j k v⟩
  have := sk m i
  have := sk m j
  have := sk m k
  exact ⟨k,i,get k i (by omega)⟩

/-- The order-three consequence has two mathematical inputs: the cycle
bound and the profile theorem for an extremal quadrangle under a cap of two.
The unit-lifting property identifies the chosen local ring inside K. -/
theorem order_three_from_geometry (lower : DyadicSlope)
    {R F K : Type} [CommRing R] [IsDomain R] [NeZero (2:R)] [Field F]
    [CharP F 2] [Field K] [CharZero K] (φ : R →+* F) (f : R →+* K)
    (ker : ∀ x, φ x = 0 → (2:R) ∣ x) (units : ∀ x, φ x ≠ 0 → IsUnit x)
    (inj : Function.Injective f) (q : R) (T : Matrix Label Label K)
    (w : K → ℤ) (sq : q ^ 2 = 5) (rank : T.rank ≤ 4)
    (diag : ∀ i, T i i = f q) (opp : ∀ i j, i ≠ j → T i j * T j i = 1)
    (mul : ∀ x y, x ≠ 0 → y ≠ 0 → w (x*y) = w x + w y)
    (add : ∀ x y, x ≠ 0 → y ≠ 0 → x + y ≠ 0 → w (x+y) ≤ max (w x) (w y))
    (two : w 2 = -1)
    (unit_lift : ∀ x, x ≠ 0 → w x = 0 → ∃ t, f t = x ∧ φ t ≠ 0)
    (profile : Dyadic.QuartetProfiles φ f T (fun i j => w (T i j))) :
    ∃ i j k, i ≠ j ∧ j ≠ k ∧ i ≠ k ∧ 3 ≤ w (T i j * T j k * T k i) := by
  let W : Weights := fun i j => w (T i j)
  have fq : f q ^ 2 = 5 := by rw [← map_pow,sq,map_ofNat]
  obtain ⟨nz,sk⟩ := weight_data K (f q) T w fq diag opp mul add two
  have skew : ∀ i j, W i j = -W j i := fun i j => eq_neg_of_add_eq_zero_left (sk i j)
  have four : w 4 = -2 := by
    have e := mul 2 2 (by norm_num) (by norm_num)
    rw [show (2 : K) * 2 = 4 by norm_num,two] at e
    exact e
  have tr (x y z) : w (T x y * T y z * T z x) = Dyadic.chordTriangle W x y z := by
    rw [mul _ _ (mul_ne_zero (nz x y) (nz y z)) (nz z x),mul _ _ (nz x y) (nz y z)]
    rfl
  have lift (a i j) (h : Dyadic.chordTriangle W a i j = 2) :
      ∃ t, f t = f 4 * (T a i * T i j * T j a) ∧ φ t ≠ 0 := by
    rw [map_ofNat]
    have n := mul_ne_zero (mul_ne_zero (nz a i) (nz i j)) (nz j a)
    apply unit_lift _ (mul_ne_zero (by norm_num) n)
    rw [mul _ _ (by norm_num) n,four,tr,h]
    decide
  obtain ⟨i,j,k,a,b,c,t⟩ := Dyadic.order_three_of_profiles φ f ker units inj T q sq
    rank diag opp W skew (lower K (f q) T w fq rank diag opp mul add two) lift profile
  exact ⟨i,j,k,a,b,c,by rw [tr]; exact t⟩

/-- Separately record the remaining geometric input to the six-line proof. -/
def FourIndependent : Prop := ∀ S : SIC, S.FullSpark4

/-- All ten marked entries must use the same injection of six labels. -/
def SixConjugates : Prop :=
  ∀ (S : SIC) (B : Finset Label), B.card = 6 →
    ∀ a ∈ B, ∃ τ : Equiv.Perm Label, Six.ten S B a τ

theorem of_six (ind : FourIndependent) (localMatch : SixConjugates) : Unrestricted := by
  apply of_classification
  intro S
  obtain ⟨B,hb,_,h⟩ := Six.six_reduction S (ind S)
  obtain ⟨a,ha⟩ := Finset.card_pos.mp (show 0 < B.card by omega)
  exact (h a ha).mpr (localMatch S B hb a ha)

#print axioms of_six
/-- A sufficient five-label condition. Both tests concern the same five rays. -/
def FiveWitnesses : Prop :=
  ∀ S : SIC, ∃ t : Six.I → Label, Five.regularTest S t ∧
    ∃ a ∈ Five.base t, ∃ τ : Equiv.Perm Label, Six.ten S (Five.base t) a τ

theorem of_five (ind : FourIndependent) (test : FiveWitnesses) : Unrestricted := by
  apply of_classification
  intro S
  obtain ⟨t,h,a,ha,τ,m⟩ := test S
  exact (Five.six_entries S (ind S) t h a ha).2.mpr ⟨τ,m⟩

#print axioms of_five
/-- The low range has an external integer certificate. The high range remains open. -/
theorem of_flows (ind : FourIndependent) (base : ∀ S : SIC, Flow.low S)
    (test : ∀ S : SIC, Flow.high S) : Unrestricted := by
  apply of_classification
  exact fun S => (Flow.split_test S (ind S) (base S)).mp (test S)

#print axioms of_flows
/-- The extra profile premise records the written width argument. -/
theorem of_short_flows (ind : FourIndependent) (base : ∀ S : SIC, Flow.low S)
    (shape : ∀ S : SIC, Flow.profiles S) (test : ∀ S : SIC, Flow.middle S) :
    Unrestricted := by
  apply of_classification
  exact fun S => (Flow.cut_iff S (ind S) (base S) (shape S)).mp (test S)

#print axioms of_short_flows
private theorem separated_columns (S : SIC) :
    ∀ i j, i ≠ j → ∀ z : ℂ, S.v j ≠ z • S.v i := by
  intro i j ij z h
  have scale : star (z • S.v i) = star z • star (S.v i) := by funext l; simp
  have u := S.unit j
  rw [h,overlap,scale,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,
    ← overlap,S.unit,mul_one,Complex.star_def,← Complex.normSq_eq_conj_mul_self] at u
  have e := S.angle i j ij
  rw [h,overlap,dotProduct_smul,smul_eq_mul,← overlap,S.unit,mul_one] at e
  rw [e] at u
  norm_num at u

/-- The outstanding assertion is a single upper bound for a nonnegative
polynomial in the real parts of normalized triple products. -/
theorem unrestricted_iff_energy :
    Unrestricted ↔ ∀ S : SIC, Link.energy S ≤ 0 := by
  constructor
  · intro uni S
    have result := (uni S.v (1/5) S.unit S.angle (separated_columns S)).2
    exact ((Link.energy_iff S).mpr result).le
  · intro h
    exact of_classification (fun S =>
      (Link.energy_iff S).mp (le_antisymm (h S) (Link.energy_nonneg S)))

#print axioms unrestricted_iff_energy
/-- A fixed mark suffices. The universal implication is conditional in Lean. -/
theorem unrestricted_iff_one_mark (a : Label) :
    Unrestricted ↔ ∀ S : SIC, Link.binary S a ∧ Link.balance S a := by
  constructor
  · intro uni S
    exact (Link.one_mark_iff S a).mpr
      (uni S.v (1/5) S.unit S.angle (separated_columns S)).2
  · intro h
    exact of_classification (fun S => (Link.one_mark_iff S a).mp (h S))

theorem unrestricted_iff_local (a : Label) :
    Unrestricted ↔ ∀ S : SIC, Link.localEnergy S a ≤ 0 := by
  constructor
  · intro uni S
    exact ((Link.local_iff S a).mpr
      (uni S.v (1/5) S.unit S.angle (separated_columns S)).2).le
  · intro h
    exact of_classification (fun S =>
      (Link.local_iff S a).mp (le_antisymm (h S) (Link.local_nonnegative S a)))

#print axioms unrestricted_iff_one_mark
#print axioms unrestricted_iff_local

theorem unrestricted_iff_rational (a : Label) :
    Unrestricted ↔ ∀ S : SIC, Link.rationalTest S a := by
  constructor
  · intro uni S
    exact (Link.rational_iff S a).mpr
      (uni S.v (1/5) S.unit S.angle (separated_columns S)).2
  · intro h
    exact of_classification (fun S => (Link.rational_iff S a).mp (h S))

#print axioms unrestricted_iff_rational
/-- The arithmetic construction of the three tables and the verification
of their hypotheses are external to this Lean implication. -/
theorem of_anchor_evidence (h : ∀ S : SIC, Nonempty (Anchor.Evidence S)) :
    Unrestricted :=
  of_classification (fun S => by
    obtain ⟨e⟩ := h S
    exact e.standard)

#print axioms of_anchor_evidence

/-- The diagonal route uses no auxiliary assumption on the unknown lines.
The two inputs concern the fixed graph reduction and the 637 stored rows. -/
theorem of_diagonal_entries (g : Anchor.Slots.Reduction)
    (h : Anchor.Data.DiagonalEntries) : Unrestricted :=
  of_classification (Anchor.Data.via_diagonal g h)

theorem of_direct_entries (g : Anchor.Data.Reduction)
    (h : Anchor.Data.DiagonalEntries) : Unrestricted :=
  of_classification (Anchor.Data.via_direct g h)

/-- The original comparison using both triangles is an alternative. -/
theorem of_full_comparison (g : Anchor.Data.Reduction)
    (hg : 16 * Anchor.Round.gramNumerator Anchor.Data.fixedOutput ≤ 2^96)
    (ht : 16 * Anchor.Round.traceNumerator Anchor.Data.fixedOutput ≤ 2^48) : Unrestricted :=
  of_classification (Anchor.Data.via_checks g ⟨Anchor.Data.scales_checked,hg,ht⟩)

#print axioms of_diagonal_entries
#print axioms of_direct_entries
#print axioms of_full_comparison

/-- The higher charges already have closed kernel proofs. -/
theorem of_remaining_columns (g : Anchor.Slots.Reduction)
    (h : Anchor.Measure.Remaining) : Unrestricted :=
  of_classification (Anchor.Measure.standard g h)

#print axioms of_remaining_columns

/-- The arithmetic elimination and the selector map are closed.
The remaining tests involve only specified intervals of the fixed tables. -/
theorem of_pending (p : Anchor.Replay.Pending) : Unrestricted :=
  of_classification p.standard

#print axioms of_pending


#print axioms order_three_from_geometry
#print axioms phases_from_slope
#print axioms of_classification
#print axioms triangle_of_large_cycle
end Sic4.Working

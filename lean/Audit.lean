import Sic4
import Lean.Util.CollectAxioms

/-! Regression checks for theorem statements and axiom dependencies. -/

open Sic4 Matrix
open scoped Matrix

example (S : SIC) : LinearIndependent ℂ S.P := S.independent

example (S : SIC) : (∑ i, S.P i) = (4 : ℂ) • (1 : Mat) := S.tight

example (S : SIC) (U : Mat) (σ : Equiv.Perm Label)
    (hu : U * Uᴴ = 1) (h : ∀ i, U * S.P i * Uᴴ = S.P (σ i)) :
    ((fixed σ).card : ℝ) = Complex.normSq U.trace :=
  S.fixed_normSq U σ hu h

example (S : SIC) (U : Mat) (σ : Equiv.Perm Label) (c : ℂ)
    (h : ∀ i, U * S.P i = S.P (σ i) * U)
    (hc : c ≠ 0) (hU : U * U = c • (1 : Mat)) (hm : ∃ b, σ b ≠ b) :
    ∀ a, σ a ≠ a :=
  S.projective_involution_free h hc hU hm

example (S : SIC) (U : Mat) (σ : Equiv.Perm Label) (c : ℂ)
    (hu : Uᴴ * U = 1) (h : ∀ i, U * S.P i * Uᴴ = S.P (σ i))
    (hU : U * U = c • (1 : Mat)) (hne : ∀ t : ℂ, U ≠ t • (1 : Mat)) :
    ∀ a, σ a ≠ a :=
  S.unitary_involution_free hu h hU hne

-- This tests the original dimension, normalization, conjugation convention and
-- quantifiers even if the internal definitions change in a future revision.
example (v : Fin 16 → Fin 4 → ℂ)
    (huv : ∀ i, star (v i) ⬝ᵥ v i = 1)
    (hang : ∀ i j, i ≠ j → Complex.normSq (star (v i) ⬝ᵥ v j) = 1 / 5)
    (U : Matrix (Fin 4) (Fin 4) ℂ) (σ : Equiv.Perm (Fin 16))
    (hu : Uᴴ * U = 1)
    (act : ∀ i, ∃ z : ℂ, Complex.normSq z = 1 ∧ U *ᵥ v i = z • v (σ i))
    (order : ∀ i, σ (σ i) = i) (moves : ∃ b, σ b ≠ b) :
    (∀ a, σ a ≠ a) ∧ U.trace = 0 :=
  ⟨(SIC.mk v huv hang).ray_involution_free hu act order moves,
   (SIC.mk v huv hang).ray_involution_traceless hu act order moves⟩

example (v : Fin 16 → Fin 4 → ℂ)
    (huv : ∀ i, star (v i) ⬝ᵥ v i = 1)
    (hang : ∀ i j, i ≠ j → Complex.normSq (star (v i) ⬝ᵥ v j) = 1 / 5)
    (U : Matrix (Fin 4) (Fin 4) ℂ) (σ : Equiv.Perm (Fin 16))
    (hu : U * Uᴴ = 1)
    (act : ∀ i, ∃ z : ℂ, Complex.normSq z = 1 ∧ U *ᵥ v i = z • v (σ i)) :
    (((Finset.univ.filter fun i => σ i = i).card : ℕ) : ℝ) = Complex.normSq U.trace := by
  let S := SIC.mk v huv hang
  exact S.fixed_normSq U σ hu (S.projector_action act)


-- Start with sixteen columns. Unfold both equivalence and the Heisenberg
-- orbit so this check cannot pass merely by weakening a named predicate.
example (v : Fin 16 → Fin 4 → ℂ)
    (huv : ∀ i, star (v i) ⬝ᵥ v i = 1)
    (hang : ∀ i j, i ≠ j → Complex.normSq (star (v i) ⬝ᵥ v j) = 1 / 5)
    (U : Matrix (Fin 4) (Fin 4) ℂ) (σ : Equiv.Perm (Fin 16))
    (hu : Uᴴ * U = 1)
    (act : ∀ i, ∃ z : ℂ, Complex.normSq z = 1 ∧ U *ᵥ v i = z • v (σ i))
    (moves : ∃ i, σ i ≠ i) :
    (∃ (e : Equiv.Perm (Fin 16)) (V : Mat), Vᴴ * V = 1 ∧
      ∀ i, ∃ z : ℂ, Complex.normSq z = 1 ∧ V *ᵥ v i = z • standard.v (e i)) ∧
    (∃ (X Y : Mat) (a : Fin 16) (e : Fin 4 × Fin 4 ≃ Fin 16),
      Xᴴ * X = 1 ∧ Yᴴ * Y = 1 ∧ X^4 = 1 ∧ Y^4 = 1 ∧ Y*X = Complex.I • (X*Y) ∧
      ∀ p : Fin 4 × Fin 4, ∃ z : ℂ, Complex.normSq z = 1 ∧
        (X ^ p.1.val * Y ^ p.2.val) *ᵥ v a = z • v (e p)) ∧
    Nat.card (SIC.mk v huv hang).symmetryGroup = 48 ∧
    (∀ a, (SIC.mk v huv hang).J a = -648 + 294 * Real.sqrt 5) := by
  obtain ⟨eqv,⟨X,Y,a,e,h,orb⟩,card⟩ := (SIC.mk v huv hang).single_symmetry U σ hu act moves
  exact ⟨eqv,⟨X,Y,a,e,h.unit_X,h.unit_Y,h.fourth_X,h.fourth_Y,h.commute,orb⟩,card,eqv.J_value⟩

example (S : SIC) :
    Nat.card S.symmetryGroup = 1 ∨ (S.IsStandard ∧ Nat.card S.symmetryGroup = 48) :=
  S.symmetry_dichotomy

example (S : SIC) (a : Label) : -66 * Real.sqrt 5 ≤ S.J a ∧ S.J a ≤ 30 * Real.sqrt 5 :=
  S.J_bounds a

example (S T : SIC) (h : 12 ≤ (S.common T).card) :
    ∃ σ : Equiv.Perm Label, ∀ i, S.P i = T.P (σ i) := S.twelve_common T h

example {K : Type*} [Field K] {c : K} (R : Reciprocal K c) : 5 * c = 1 := R.forced_angle

example (S : SIC) (a : Label) :
    Real.sqrt 5 * (16 * (Real.sqrt 393 - 15) / 7 - 66) ≤ S.J a :=
  S.J_compressed_lower a

example (v : Fin 16 → Fin 4 → ℂ) (c : ℝ)
    (huv : ∀ i, star (v i) ⬝ᵥ v i = 1)
    (hang : ∀ i j, i ≠ j → Complex.normSq (star (v i) ⬝ᵥ v j) = c)
    (hd : ∀ i j, i ≠ j → ∀ z : ℂ, v j ≠ z • v i) : c = 1/5 :=
  distinct_angle v c huv hang hd

example (S : SIC) : Real.sqrt 5 ∈ S.realTripleField := S.sqrt_five_mem

example (S : SIC) (σ : S.orientedField →+* ℝ) : False := S.no_real_oriented σ

example {K : Type*} [Field K] {c : K} (R : Reciprocal K c) :
    R.gramMatrix.rank = 4 ∧ ringChar K ≠ 2 ∧ ringChar K ≠ 5 :=
  ⟨R.gram_rank, R.characteristic⟩

-- Recovering an arbitrary reciprocal Gram from the equilibrium space
-- only uses the inclusion in this direction.
example {K : Type*} [Field K] {c : K} (R T : Reciprocal K c)
    (incl : ∀ h, R.equilibrium h → T.equilibrium h) :
    Reciprocal.gaugeRelated R.gram T.gram ∨
    Reciprocal.gaugeRelated R.gram (fun i j => T.gram j i) :=
  R.equilibrium_recovery T incl

example (S : SIC) :
    S.IsStandard ↔ ∃ σ : Equiv.Perm Label, σ ≠ 1 ∧ S.preservesEquilibria σ :=
  S.standard_iff_equilibrium

-- The cardinality bound ranges over the actual ray permutations.
example (v : Fin 16 → Fin 4 → ℂ)
    (huv : ∀ i, star (v i) ⬝ᵥ v i = 1)
    (hang : ∀ i j, i ≠ j → Complex.normSq (star (v i) ⬝ᵥ v j) = 1 / 5) :
    let G := (SIC.mk v huv hang).symmetryGroup
    (∀ i : Fin 16, Nat.card (MulAction.stabilizer G i) = 1 ∨
      Nat.card (MulAction.stabilizer G i) = 3) ∧ Nat.card G ∣ 48 ∧ Nat.card G ≠ 24 :=
  (SIC.mk v huv hang).symmetry_bounds

example : ∃ S : SIC, Nat.card S.symmetryGroup = 48 ∧ S.WeylCovariant :=
  ⟨standard, standard_symmetry_order, standard_weyl_covariant⟩

example (S : SIC) (U : Mat) (σ : Equiv.Perm Label)
    (hu : Uᴴ * U = 1) (ha : S.PermutesRays U σ)
    (order : ∀ i, σ (σ i) = i) (moves : ∃ b, σ b ≠ b) :
    ∃ c : ℂ, Complex.normSq c = 1 ∧ S.InvolutionData (c • U) σ :=
  S.involution_structure hu ha order moves

example (S : SIC) (G : Subgroup (Equiv.Perm Label)) (h : G ≤ S.symmetryGroup)
    (ht : MulAction.IsPretransitive G Label) :
    ∃ σ ∈ G, ∃ τ ∈ G, ∃ U V : Mat, S.JointData U V σ τ :=
  S.hermitian_pair h ht

example (S : SIC) (σ : Equiv.Perm Label) (ho : orderOf σ = 3)
    (U : Mat) (hu : Uᴴ * U = 1)
    (ha : ∀ i, ∃ c : ℂ, Complex.normSq c = 1 ∧ U *ᵥ S.v i = c • S.v (σ i)) :
    ∃ (a : Label) (W : Mat), S.ThirdData W σ a ∧ (thirdReps σ).card = 5 ∧
      ∀ X : ℂ, (∏ i ∈ thirdReps σ, (X - (Real.sqrt 5 : ℂ) * (W * S.P i).trace)) =
        X^5 - (Real.sqrt 5 : ℂ)*X^4 + 2*X^3 - 2*X^2 + (Real.sqrt 5 : ℂ)*X - 1 :=
  S.third_orbit_polynomial σ ⟨U,hu,ha⟩ ho

-- These signatures keep the moment of degree one and allow β = 0 in the descent.
section
open scoped Classical
variable {K : Type*} [Field K] [CharP K 3] {α β γ r S g : K}

example {I : Type*} [Fintype I] (s f : I → K)
    (hβ : β ≠ 0) (hr : r ^ 3 = α + β * r)
    (hs : ∀ i, s i ^ 3 = α + β * s i)
    (h₀ : ∑ i, f i = 0) (h₂ : ∑ i, f i * s i ^ 2 = 0) :
    (∑ i ∈ Finset.univ.filter (fun i => s i = r), f i) =
      -r / β * ∑ i, f i * s i :=
  Marked.level_sum s f hβ hr hs h₀ h₂

example (hα : α ≠ 0) (hS : S ≠ 0) (hg : g ≠ 0)
    (hs1 : S ≠ 1) (hg1 : g ≠ 1) (hv1 : g * S ≠ 1)
    (h : α * S ^ 2 + β * S * g ^ 2 + γ * g = 0) :
    let v := g * S
    let u := β * v + γ
    v * α * u * (v - 1) * (v * u + α) * (v ^ 2 * α + u) ≠ 0 :=
  Marked.descent_units hα hS hg hs1 hg1 hv1 h

end

-- The first check allows a singular pencil and an arbitrary coefficient ring.
example {R : Type*} [CommRing R] (B D : Matrix (Fin 2) (Fin 2) R) :
    (fromBlocks 0 B Bᵀ D).det = B.det ^ 2 :=
  Marked.pencil_square B D

example {K I : Type*} [Field K] [Fintype I] (u v S Y Z H b m n : I → K)
    {a C : K} (ha : a ≠ 0) (hs : Marked.annihilatesAffine u v S)
    (hy : ∑ i, Y i = a) (hh : ∑ i, u i * H i = C)
    (hz : ∑ i, v i * Z i = C) (hz₀ : ∑ i, Z i = 0)
    (hz₁ : ∑ i, u i * Z i = 0)
    (diag : ∀ i, a * (u i * H i + v i * Z i) + b i * S i - C * Y i = 0)
    (mixed : ∑ i, (n i * S i + m i * Z i) ≠ 0) :
    ∃ w : I → K, w ≠ 0 ∧ Marked.annihilatesAffine u v w :=
  Marked.fiber_dependence u v S Y Z H b m n ha hs hy hh hz hz₀ hz₁ diag mixed

example {K : Type*} [Field K] {n : ℕ} {z w : Fin n → K}
    (hz : Function.Injective z) (hne : ∀ i, z i ≠ 0)
    (h : ∀ j : Fin n, (∑ i, w i * z i ^ (j.val + 1)) = 0) : w = 0 :=
  Marked.positive_moments hz hne h

example {K : Type*} [Field K] {p q t t' d d' X Y : K}
    (ht : t ≠ t') (hd : t * d = p) (hd' : t' * d' = p)
    (h : 1 + p * q + X * Y + t * q * Y + d * X = 0)
    (h' : 1 + p * q + X * Y + t' * q * Y + d' * X = 0) :
    t * t' * q * Y = p * X ∧
      1 + p * q + X * Y + (t + t') * q * Y = 0 :=
  Defect.pair_constraints ht hd hd' h h'

example {K : Type*} [Field K] (X U : Matrix (Fin 16) (Fin 4) K)
    (Y V : Matrix (Fin 4) (Fin 16) K) (M : Matrix (Fin 16) (Fin 16) K)
    (he : ∀ i j, M i j = (X * Y) i j * (U * V) i j)
    (hr : 11 ≤ (Power.rowTensor X U).rank) (hc : 11 ≤ (Power.colTensor Y V).rank) :
    6 ≤ M.rank :=
  Power.tensor_obstruction X U Y V M he hr hc

example {K : Type*} [Field K] {d : K} (hd : d^2 = -1) (m : ℕ) :
    d ^ (3 ^ m) = (-1 : K) ^ m * d :=
  TwoAnchor.orientation_power hd m

example {I A B : Type*} {p : I → A} {q : I → B}
    (h : ∀ i j, p i = p j ∨ q i = q j) :
    (∀ i j, p i = p j) ∨ ∀ i j, q i = q j :=
  TwoAnchor.one_slot h

example {K : Type*} [Field K] [CharP K 3] {x c p : K} (hc : c^2 = -1)
    (hp : (p * (1+c))^2 = 1) (hd : x*p = x^2-x-1)
    (hx : x^3 * (x-1)^2 = c * (x+1)^2) : False :=
  EdgeLevels.five_level_exclusion hc hp hd hx

example {R : Type*} [Ring R] (two : ∀ a : R, a + a = 0 → a = 0)
    {P Z : R} (hp : P * P = P) (h : Z * P + P * Z = 0) :
    Z * P = 0 ∧ P * Z = 0 :=
  Triangles.projection_zero two hp h

example {K : Type*} [Field K] {z w a b x y : K}
    (ha : a ≠ 0) (hb : b ≠ 0) (hw : z ≠ w)
    (h : a * x + b * y = 0) (k : z * a * x + w * b * y = 0) :
    x = 0 ∧ y = 0 :=
  ThreeSpace.odd_obstruction ha hb hw h k

example {K : Type*} [Field K] {a b c : K} (h3 : (3 : K) = 0)
    (h : a * (a*a - b*c) - b * (c*a - b*b) + c * (c*c - a*b) = 0) :
    a + b + c = 0 :=
  ThreeSpace.cyclic_sum h3 h

example {K : Type*} [Field K] [CharP K 3] {p r : K} (hr : p*r = 1)
    (h : SixLevels.C p = 0) (k : SixLevels.C r = 0) : False :=
  SixLevels.incompatible h (SixLevels.reciprocal hr k)

example {K : Type*} [Field K] {a b c d : K} (hs : a+b = c+d)
    (hp : a*b = c*d) (hne : a ≠ c) : a = d :=
  ThreeSpace.exchange_root hs hp hne

example {K : Type*} [Field K] {s t a b : K} (det : (s+t)^2 = a*b)
    (shift : t^2 = a*b) (h3 : (3 : K) = 0) : s = 0 ∨ s = t :=
  EdgeField.singleton_choice det shift h3

example {K : Type*} [Field K] {a b c d e f : K} (two : (2 : K) ≠ 0)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hd : d ≠ 0) (he : e ≠ 0) (hf : f ≠ 0)
    (h : b+c+d+e+f = a+1)
    (k : b^2+c^2+d^2+e^2+f^2 = a^2+1)
    (p : b⁻¹+c⁻¹+d⁻¹+e⁻¹+f⁻¹ = a⁻¹-1)
    (q : (b⁻¹)^2+(c⁻¹)^2+(d⁻¹)^2+(e⁻¹)^2+(f⁻¹)^2 = (a⁻¹)^2+1) :
    a = b ∨ a = c ∨ a = d ∨ a = e ∨ a = f :=
  FiveDoubles.collision two ha hb hc hd he hf h k p q

example {K : Type*} [Field K] {x s : K} (h3 : (3 : K) = 0)
    (hx : x*s = x^2-1) (hs : (s^2)^3 = s^2) : x^9 = x :=
  EdgeField.square_trace h3 hx hs

example {T E : Type*} [Fintype T] [Fintype E] (m : T → E → ℕ)
    (n : Fintype.card E = 120) (size : ∀ t, ∑ e, m t e = 3)
    (bound : ∀ t, ∑ e, m t e * (∑ u, m u e) ≤ 16) :
    Fintype.card T ≤ 211 :=
  TriangleCount.triples m n size bound

example {K : Type*} [Field K] {d δ k m A L q : K} (hd : d ≠ 0)
    (hw : δ*k^2*(m*d*L) = 1-d^2)
    (hq : q = -k^2*(m*A*L)) : δ*q = A*(d-d⁻¹) :=
  DoubleReduction.weighted_mean hd hw hq

example {K : Type*} [Field K] {a b x y : K} (hne : a^2 ≠ b^2)
    (h : a*x+b*y=0) (k : a*y+b*x=0) : x=0 ∧ y=0 :=
  DoubleReduction.exceptional hne h k

example {K : Type*} [Field K] [CharP K 3] {a b : K}
    (h : (a-1)*b=a+1) (k : (a^2-a-1)*(b^2-b-1) = -a*b) : a^2= -1 :=
  PairedRanks.paired_root h k

example {K : Type*} [Field K] {r s a b : K} (ha : a ≠ 0)
    (h : r*a=s*b) (k : s*a=r*b) : r^2=s^2 :=
  PairedRanks.sign_square ha h k

example {K : Type*} [Field K] {d e a b : K} (h : d ≠ e)
    (hp : 1+d*e ≠ 0) (hu : e*a+d*b=0) (hv : (e^2-1)*a+(d^2-1)*b=0) :
    a=0 ∧ b=0 :=
  LevelSwaps.separate h hp hu hv

example {K : Type*} [Field K] [CharP K 3] {x y : K}
    (h : (x-y)^2=2*x*y) : x+y=0 :=
  LevelSwaps.opposite_signs h

example {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (b : V →ₗ[K] Module.Dual K V) (hb : Function.Injective b)
    (W : Submodule K V) (h : ∀ x ∈ W, ∀ y ∈ W, b x y = 0)
    (hw : Module.finrank K W = 6) (hd : Module.finrank K V = 11) : False :=
  PrincipalDescent.six_in_eleven b hb W h hw hd

example {K : Type*} [Field K] (a : Fin 8 → K)
    (h : ∀ i j, i ≠ j → a i*a j=0) (ht : ∑ i, a i = 1) :
    ∃ i, ∀ j, a j = if j=i then 1 else 0 :=
  PrincipalDescent.diagonal_square a h ht

example {a : Label} (h : SIC.NoShapePole a) : (SIC.shapeChart a).Finite :=
  SIC.finite_chart_of_no_pole h

example {a : Label} (h : SIC.NoShapePole a) :
    ∃ B : Set SIC, B.Finite ∧ ∀ S : SIC, ∃ T ∈ B, S.EquivalentVia T 1 :=
  SIC.finite_physical_of_no_pole h

example {a : Label} (hi : (SIC.shapeChart a).Infinite) : SIC.CriticalShape a :=
  SIC.critical_of_infinite hi

example (a : Label) : SIC.NoShapePole a ↔ ¬ SIC.CriticalShape a :=
  SIC.noPole_iff_no_critical a

example {a : Label} (h : ¬ SIC.CriticalShape a) :
    (SIC.shapeChart a).Finite ∧
    (∀ G ∈ SIC.shapeChart a, ∀ i j, IsAlgebraic ℚ (G i j)) ∧
    (∃ B : Set (Matrix Label Label ℂ), B.Finite ∧
      B ⊆ SIC.rawShapes ∧ ∀ G ∈ SIC.rawShapes, ∃ H ∈ B, Reciprocal.gaugeRelated G H) ∧
    (∃ B : Set SIC, B.Finite ∧ ∀ S : SIC, ∃ T ∈ B, S.EquivalentVia T 1) :=
  SIC.finiteness_of_no_critical h

example {a : Label} (hi : (SIC.shapeChart a).Infinite) :
    ∃ (K : Type) (_ : Field K) (_ : IsAlgClosed K) (V : ValuationSubring K)
      (_ : ℚ →+* V) (R : Reciprocal K (1/5)) (A : PoleReduction.Gauge R V)
      (ρ : PoleScale.LogGroup V), (∀ i, R.gram a i = 1) ∧ SIC.StrictLeading A ρ ∧
        A.leading.rank = 4 ∧ (SIC.coreMatrix A).rank = 4 :=
  SIC.rank_four_of_infinite hi

example {K : Type} [Field K] {V : ValuationSubring K} {R : Reciprocal K (1/5)}
    {A : PoleReduction.Gauge R V} {ρ : PoleScale.LogGroup V}
    (hs : SIC.StrictLeading A ρ) (c : ℚ →+* V) :
    A.leading.rank = 4 ∧ (SIC.coreMatrix A).rank = 4 :=
  ⟨hs.rank_four c,hs.core_rank_four c⟩

example {K : Type} [Field K] {V : ValuationSubring K}
    [CharZero (IsLocalRing.ResidueField V)] {R : Reciprocal K (1/5)}
    {p : Fin 3 ↪ Label} {e k : IsLocalRing.ResidueField V}
    (m : FourierTail.Interior R p e k) (he : e^2+e+1=0) (hk : 15*k*(1-k)=4) :
    (FourierTail.endpoints R p e).card ≤ 7 := m.endpoint_bound he hk

example {a : Label} (hi : (SIC.shapeChart a).Infinite) :
    ∃ (K : Type) (_ : Field K) (_ : IsAlgClosed K) (V : ValuationSubring K)
      (_ : ℚ →+* V) (R : Reciprocal K (1/5)) (A : PoleReduction.Gauge R V)
      (ρ : PoleScale.LogGroup V), (∀ i, R.gram a i = 1) ∧ SIC.StrictLeading A ρ ∧
        A.leading.rank = 4 ∧ (SIC.coreMatrix A).rank = 4 ∧ PoleCycles.Triangle (SIC.coreMatrix A) :=
  SIC.triangle_of_infinite hi

example {K : Type} [Field K] {V : ValuationSubring K} {R : Reciprocal K (1/5)}
    {A : PoleReduction.Gauge R V} {ρ : PoleScale.LogGroup V}
    (hs : SIC.StrictLeading A ρ) (c : ℚ →+* V) :
    ∃ i j k : Label, i ≠ j ∧ j ≠ k ∧ k ≠ i ∧
      PoleScale.weight V (R.gram i j * R.gram j k * R.gram k i) = (3:ℕ) • ρ :=
  hs.max_triple c

example {K : Type} [Field K] {V : ValuationSubring K} {R : Reciprocal K (1/5)}
    {A : PoleReduction.Gauge R V} {ρ : PoleScale.LogGroup V}
    (hs : SIC.StrictLeading A ρ) (c : ℚ →+* V)
    {U W Z T : Set (SIC.activeRows A)}
    (h : PolePartition.FourBlocks (SIC.coreMatrix A) U W Z T) : False :=
  hs.no_four c h

example {a : Label} (hi : (SIC.shapeChart a).Infinite) :
    ∃ (K : Type) (_ : Field K) (_ : IsAlgClosed K) (V : ValuationSubring K)
      (_ : ℚ →+* V) (R : Reciprocal K (1/5)) (A : PoleReduction.Gauge R V)
      (ρ : PoleScale.LogGroup V), (∀ i, R.gram a i = 1) ∧ SIC.StrictLeading A ρ ∧
        A.leading.rank = 4 ∧ (SIC.coreMatrix A).rank = 4 ∧
        PoleCycles.Triangle (SIC.coreMatrix A) ∧ PoleCycles.Quadrangle (SIC.coreMatrix A) :=
  SIC.cycles_of_infinite hi

example {K : Type} [Field K] {V : ValuationSubring K} {R : Reciprocal K (1/5)}
    {A : PoleReduction.Gauge R V} {ρ : PoleScale.LogGroup V}
    (hs : SIC.StrictLeading A ρ) (c : ℚ →+* V) :
    PoleCycles.Triangle A.leading ∧ PoleCycles.Quadrangle A.leading :=
  ⟨hs.triangle c,hs.quadrangle c⟩

open scoped Classical in
example {K : Type} [Field K] {V : ValuationSubring K} {R : Reciprocal K (1/5)}
    {A : PoleReduction.Gauge R V} {ρ : PoleScale.LogGroup V}
    (hs : SIC.StrictLeading A ρ) (c : ℚ →+* V) (H : Set (SIC.activeRows A)) :
    (((SIC.coreMatrix A).submatrix (Subtype.val : ↥(Hᶜ : Set (SIC.activeRows A)) → SIC.activeRows A) id).rank ≤ 1 →
      ((SIC.coreMatrix A).submatrix (Subtype.val : H → SIC.activeRows A) id).rank = 4) ∧
    (((SIC.coreMatrix A).submatrix id (Subtype.val : ↥(Hᶜ : Set (SIC.activeRows A)) → SIC.activeRows A)).rank ≤ 1 →
      ((SIC.coreMatrix A).submatrix id (Subtype.val : H → SIC.activeRows A)).rank = 4) :=
  hs.rank_stable c H

-- Neither of the next two tests accepts a finiteness hypothesis,
-- a symmetry group, an angle value or an external certificate.
example (a : Fin 16) :
    {G : Matrix (Fin 16) (Fin 16) ℂ | G.rank ≤ 4 ∧
      (∀ i, G i i = 1) ∧ (∀ i j, i ≠ j → G i j * G j i = 1/5) ∧
      ∀ j, G a j = 1}.Finite :=
  SIC.finite_chart a

example :
    ∃ B : Set SIC, B.Finite ∧
    ∀ (v : Fin 16 → Fin 4 → ℂ) (c : ℝ),
      (∀ i, (star (v i)) ⬝ᵥ v i = 1) →
      (∀ i j, i ≠ j → Complex.normSq ((star (v i)) ⬝ᵥ v j) = c) →
      (∀ i j, i ≠ j → ∀ z : ℂ, v j ≠ z • v i) →
      c = 1/5 ∧ ∃ T ∈ B, ∃ U : Matrix (Fin 4) (Fin 4) ℂ, Uᴴ * U = 1 ∧
        ∀ i, ∃ z : ℂ, Complex.normSq z = 1 ∧ U *ᵥ v i = z • T.v i :=
  Sic4.finite_equiangular

example (a : Label) : ¬ SIC.CriticalShape a := SIC.no_critical a

example (S : SIC) (a i j : Label) :
    IsAlgebraic ℚ (S.triple a i j) := S.algebraic_triple a i j

-- Residue characteristic three, with no hypothesis on the value group
-- or on an integral factorization of the matrix.
open IsLocalRing in
example {K : Type} [Field K] (V : ValuationSubring K) [CharP (ResidueField V) 3]
    {q : K} (hq : q^2 = 5) (T : Matrix (Fin 16) (Fin 16) K)
    (rk : T.rank ≤ 4) (diag : ∀ i, T i i = q)
    (opp : ∀ i j, i ≠ j → T i j * T j i = 1)
    (a : Fin 16) (row : ∀ j, j ≠ a → T a j = 1) :
    ∀ i j, T i j ∈ V ∧ (T i j)⁻¹ ∈ V :=
  SIC.scaled_units_three V hq T rk diag opp a row

example (F : Type) [Field F] [CharP F 3] (a : Fin 16) :
    {G : Matrix (Fin 16) (Fin 16) F | G.rank ≤ 4 ∧
      (∀ i, G i i = 1) ∧ (∀ i j, i ≠ j → G i j * G j i = 1/5) ∧
      ∀ j, G a j = 1}.Finite :=
  SIC.finite_ternary_chart F a

example : ∃ n : ℕ, 0 < n ∧ ∀ (F : Type) [Field F] [CharP F 3] (a : Fin 16),
    ∀ G ∈ SIC.ternaryChart F a, ∀ i j, (G i j) ^ (3 ^ n : ℕ) = G i j :=
  SIC.uniform_period

open IsLocalRing in
example : ∃ d : ℕ, 0 < d ∧ ∀ (V : ValuationSubring ℂ) [CharP (ResidueField V) 3],
    ∃ (E : Subfield (ResidueField V)) (j : ResidueField V), (E : Set (ResidueField V)).Finite ∧
      (∀ x : ResidueField V, x ∈ E ↔ x ^ (3 ^ d : ℕ) = x) ∧
      j ∈ E ∧ FourierTail.Reduces V (Real.sqrt 5 : ℂ) j ∧ j^2 = -1 ∧
      ∀ (S : SIC) (a : Label), ∃ G T U, SIC.TernaryForm V j S a G T U ∧
        ∀ i k, G i k ∈ E ∧ T i k ∈ E ∧ U i k ∈ E :=
  SIC.finite_field_descent

section
open IsLocalRing FourierTail

variable (V : ValuationSubring ℂ) [CharP (ResidueField V) 3] (a : Fin 16)
  (B : Matrix (Fin 16) (Fin 16) (ResidueField V))

-- The reduction is measured at one place, preserving the original ordering.
example (h : SIC.ReferenceChart a B) :
    ∃! G : Matrix (Fin 16) (Fin 16) ℂ, G ∈ SIC.shapeChart a ∧
      ∀ x y, Reduces V (G x y) (B x y) :=
  SIC.reference_unique_lift h

example (S : SIC) (r : ∀ i j, Reduces V (S.chartGram a i j) (B i j)) :
    S.IsStandard ↔ ∃ (t j : ResidueField V) (e : Equiv.Perm (Fin 16)),
      j^2 = -1 ∧ (t^2 - 2)^2 = -1 ∧
      ∀ x y, B x y = Walsh.modelChart t j (e a) (e x) (e y) :=
  SIC.standard_iff_reference r

example (S : SIC) (r : ∀ i j, Reduces V (S.chartGram a i j) (B i j)) :
    S.IsStandard ↔ SIC.PathRigid B ∧
      ∃ σ : Equiv.Perm (Fin 16), SIC.PreservesPaths B σ ∧ σ ≠ 1 :=
  SIC.standard_iff_rigid_symmetry r

example {t j : ResidueField V} (hj : j^2 = -1) (ht : (t^2 - 2)^2 = -1)
    (e : Equiv.Perm (Fin 16)) :
    (∃ S : SIC, ∀ x y, Reduces V (S.chartGram a x y) (Walsh.modelChart t j (e a) (e x) (e y))) ↔
      Reduces V (Real.sqrt 5 : ℂ) (t^2-2) :=
  SIC.physical_lift_iff hj ht e a

example (m : SIC.ReferenceChart a B) (n : ℕ) :
    (∀ x y, (B x y) ^ (3 ^ n : ℕ) = B x y) ↔ 4 ∣ n :=
  SIC.reference_period m n

example (h : B ∈ SIC.StandardImage V a) (S : SIC)
    (r : ∀ i j, Reduces V (S.chartGram a i j) ((B i j)^3)) : False :=
  SIC.cube_nonphysical h S r

include V in
example : Nat.card (SIC.StandardImage V a) = 435891456000 :=
  SIC.standard_image_card V a

example : Nat.card {X : Matrix Label Label (ResidueField V) // SIC.ReferenceChart a X} =
    871782912000 := SIC.reference_card V a

example (S : SIC) (h : ¬ S.IsStandard) :
    42717362688000 ≤ Nat.card (SIC.shapeChart a) :=
  SIC.chart_lower_of_nonstandard a S h

example (v : Fin 16 → Fin 4 → ℂ)
    (huv : ∀ i, star (v i) ⬝ᵥ v i = 1)
    (hang : ∀ i j, i ≠ j → Complex.normSq (star (v i) ⬝ᵥ v j) = 1 / 5)
    (bound : Nat.card (SIC.PointedChart a) ≤ 33) :
    ∃ (σ : Equiv.Perm (Fin 16)) (U : Matrix (Fin 4) (Fin 4) ℂ), Uᴴ * U = 1 ∧
      ∀ i, ∃ z : ℂ, Complex.normSq z = 1 ∧ U *ᵥ v i = z • standard.v (σ i) :=
  SIC.uniqueness_of_pointed_bound bound ⟨v,huv,hang⟩

end

-- The field of the test has three elements. The matrix entries of a
-- hypothetical configuration need not belong to this field.
example (a : Label) (S : SIC) (ns : ¬ S.IsStandard) :
    ∃ r : List SIC.Letter → ZMod 3, SIC.OddMoments a r ∧
      ∃ w, (w.length ≤ 58800 ∧ (∀ l, w.count l ≤ SIC.halfBound a l) ∧
        ∀ l, w.count l = 0 ∨ w.count l.swap = 0) ∧ r w = 1 :=
  SIC.prime_obstruction a S ns

example {D : ℕ} (size : 58800 ≤ D) (a : Label)
    (test : ∀ f : SIC.Window D → ZMod 3, SIC.WindowEquations a D f →
      ∀ w : SIC.Window D, SIC.AdmissibleWord a w.val → f w = 0)
    (S : SIC) : S.IsStandard :=
  SIC.uniqueness_of_window a size test S

open IsLocalRing in
example (V : ValuationSubring ℂ) [CharP (ResidueField V) 3] (a : Label)
    (b : Fin 33 → List SIC.Letter)
    (test : ∀ g : List SIC.Letter → ResidueField V, SIC.WordEquations a g →
      (∀ e : SIC.RootPerm a, ∀ w, g (SIC.renameWord e.val w) = g w) →
      (∀ i, g (b i) = 0) → g = 0) (S : SIC) : S.IsStandard :=
  SIC.uniqueness_of_word_test V a b test S

-- The phase test involves a common labelling. Both inputs are actual SICs.
example (S T : SIC) (h : ∀ i j, i ≠ j → S.edgePhaseProduct i j = T.edgePhaseProduct i j)
    (i j k : Label) : (T.triple i j k / S.triple i j k) ^ 16 = 1 :=
  S.triangleRatio_pow_sixteen T h i j k

example (S T : SIC) (paths : ∀ i j, Relation.ReflTransGen S.GoodEdge i j)
    (h : ∀ i j k : Label, i ≠ j → j ≠ k → k ≠ i →
      T.triple i j k / S.triple i j k = 1 ∨ T.triple i j k / S.triple i j k = -1) :
    S.EquivalentVia T 1 :=
  S.signs_of_connected T paths h

example (S : SIC) (F : Subfield ℂ) (sq : (Real.sqrt 5 : ℂ) ∈ F)
    (roots : ∀ z : ℂ, z ^ 16 = 1 → z ∈ F)
    (edge : ∀ i j, i ≠ j → S.edgePhaseProduct i j ∈ F)
    (paths : ∀ i j, Relation.ReflTransGen S.GoodEdge i j) (i j k : Label) :
    S.trianglePhase i j k ∈ F :=
  S.phase_field_of_connected paths F sq roots edge i j k

example (a : Label) (S : SIC) (ns : ¬ S.IsStandard) :
    ∃ r : List SIC.Letter → ZMod 3, SIC.OddMoments a r ∧
      ∃ w, (SIC.AdmissibleWord a w ∧ w.length ≤ 2661 ∧
        (Finset.univ.filter (fun l => 0 < w.count l)).card ≤ 45 ∧
        (∏ l, (w.count l + 1)) ≤ 2 * Nat.factorial 16) ∧ r w = 1 :=
  SIC.sparse_prime_obstruction a S ns

example {D : ℕ} (size : 2661 ≤ D) (a : Label)
    (test : ∀ f : SIC.Window D → ZMod 3, SIC.WindowEquations a D f →
      ∀ w : SIC.Window D, SIC.SparseWord a w.val → f w = 0)
    (S : SIC) : S.IsStandard :=
  SIC.uniqueness_of_sparse_window a size test S

example (S T : SIC) {a b c : Label} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (power : ∀ i j, T.triple a i j ^ 2 = S.triple a i j ^ 2)
    (rb : ∀ j, T.triple a b j = S.triple a b j)
    (rc : ∀ j, T.triple a c j = S.triple a c j) : S.EquivalentVia T 1 :=
  S.raw_adjacent_marks T ab ac bc power rb rc

example (S T : SIC) {a b : Label} (ab : a ≠ b)
    (ind : ∀ p : Fin 4 → Label, Function.Injective p → LinearIndependent ℂ (S.v ∘ p))
    (power : ∀ i j, T.triple a i j ^ 2 = S.triple a i j ^ 2)
    (rb : ∀ j, T.triple a b j = S.triple a b j) : S.EquivalentVia T 1 :=
  SIC.FullSpark4.one_row ind T ab power rb

example (S : SIC) {a b c : Label} (ab : S.GoodEdge a b) (ac : S.GoodEdge a c)
    (bc : b ≠ c) : S.squaredMark a = S.orientedField :=
  S.squaredMark_eq ab ac bc

example (S : SIC) (a : Label) : Module.Finite (S.squaredMark a) (S.markExtension a) ∧
    Module.finrank (S.squaredMark a) (S.markExtension a) ≤ 128 := S.square_index a

example (S : SIC) (a : Label)
    (ind : ∀ p : Fin 4 → Label, Function.Injective p → LinearIndependent ℂ (S.v ∘ p)) :
    Module.finrank (S.squaredMark a) (S.markExtension a) ≤ 16 :=
  SIC.FullSpark4.square_index ind a

open Sic4.SIC in
example (a : Label) (S : SIC) (ns : ¬ S.IsStandard) :
    ∃ r : List Letter → ZMod 3, OddMoments a r ∧
      ∃ (A : Finset Label) (w : List Letter), LocalTarget a A w ∧ r w = 1 ∧
        ∀ B ⊂ A, a ∈ B → ∀ u, LivesOn B u → r u = 0 :=
  SIC.local_obstruction a S ns

open Sic4.SIC in
example (a : Label) {D : ℕ} (size : 2661 ≤ D)
    (test : ∀ (A : Finset Label) (f : Window D → ZMod 3), WindowEquations a D f →
      (∀ B ⊂ A, a ∈ B → ∀ u : Window D, LivesOn B u.val → f u = 0) →
      ∀ w : Window D, LocalTarget a A w.val → f w = 0) (S : SIC) : S.IsStandard :=
  SIC.uniqueness_of_local_window a size test S

example (S : SIC) (T : Matrix Label Label ℂ) {a b : Label}
    (ab : a ≠ b) (rank : T.rank ≤ 4) (diag : ∀ i, T i i = 1)
    (pair : ∀ i j, i ≠ j → T i j * T j i = 1/5)
    (sg : ∀ i j, T i j = S.signGram i j ∨ T i j = -S.signGram i j)
    (rows : ∀ j, S.signGram a j = T a j ∧ S.signGram b j = T b j) :
    S.signGram = T :=
  SIC.SignPair.rigid (a := a) (b := b) ⟨ab,rank,diag,pair,sg,rows⟩

example (S T : SIC) {a b : Label} (ab : a ≠ b)
    (power : ∀ i j, T.triple a i j ^ 2 = S.triple a i j ^ 2)
    (row : ∀ j, T.triple a b j = S.triple a b j) : S.EquivalentVia T 1 :=
  S.one_row T ab power row

example (S : SIC) {a b : Label} (ab : S.GoodEdge a b) :
    S.squaredMark a = S.orientedField := S.squaredMark_eq_of_good ab

example (S : SIC) (a b : Label) : S.squaredMark a = S.squaredMark b :=
  S.squaredMark_independent a b

example (S : SIC) (a : Label) : Module.Finite (S.squaredMark a) (S.markExtension a) ∧
    Module.finrank (S.squaredMark a) (S.markExtension a) ≤ 2 :=
  S.quadratic_square_index a

example (S : SIC) {a b : Label} (ab : a ≠ b) :
    ∃ i ∈ SIC.others a b, S.Generates a {S.triple a i b} :=
  S.single_generator ab

example (S T : SIC) (a : Label) (ns : ¬ S.IsStandard)
    (power : ∀ i j, T.triple a i j ^ 2 = S.triple a i j ^ 2)
    (diff : ¬ S.EquivalentVia T 1) (i j : Label) (ij : i ≠ j) :
    5 ≤ (S.disagreement T i j).card ∧ (S.disagreement T i j).card ≤ 9 :=
  S.every_edge_separated T a ns power diff i j ij

example (S : SIC) (F : Subfield ℂ) (roots : ∀ z : ℂ, z ^ 16 = 1 → z ∈ F)
    (edge : ∀ i j, i ≠ j → S.edgePhaseProduct i j ∈ F) :
    let L := IntermediateField.adjoin F (S.orientedField : Set ℂ)
    IsGalois F L ∧ IsCyclic (L ≃ₐ[F] L) ∧ Module.finrank F L ∣ 16 :=
  S.edge_cyclic F roots edge

example (S : SIC) (a : Label) (proper : S.squaredMark a ≠ S.orientedField) :
    ∃ T : SIC, ¬ S.EquivalentVia T 1 ∧
      (∀ i j, T.triple a i j ^ 2 = S.triple a i j ^ 2) ∧
      (∃ σ : ℂ →+* ℂ, (∀ z ∈ S.squaredMark a, σ z = z) ∧
        ∀ i j, σ (S.triple a i j) = T.triple a i j ∧ σ (T.triple a i j) = S.triple a i j) ∧
      ∀ U : SIC, (∀ i j, U.triple a i j ^ 2 = S.triple a i j ^ 2) →
        S.EquivalentVia U 1 ∨ T.EquivalentVia U 1 :=
  S.two_square_classes a proper

example (S T : SIC) (a : Label) (std : S.IsStandard)
    (power : ∀ i j, T.triple a i j ^ 2 = S.triple a i j ^ 2) :
    S.EquivalentVia T 1 := S.labelled_standard_squares T std a power

example (S : SIC) {A B : Finset Label} (ha : S.SkewSet A) (hb : S.SkewSet B)
    (ma : A.card = 4) (mb : B.card = 4) (ne : A ≠ B) : (A ∩ B).card ≤ 2 :=
  ha.inter_le_two hb ma mb ne

example (S T : SIC) (a : Label)
    (power : ∀ i j, T.triple a i j ^ 2 = S.triple a i j ^ 2) :
    ∃ b : Bool, ∃ A : Finset Label, A.card = 5 ∧ TwoGraph.Mono (S.faceColor T) b A :=
  S.squares_homogeneous_five T a power

example (S T : SIC) (a : Label)
    (power : ∀ i j, T.triple a i j ^ 2 = S.triple a i j ^ 2) :
    S.EquivalentVia T 1 ∨ (¬ S.IsStandard ∧ S.FiveObstruction T) :=
  S.marked_square_alternative T a power

example (S T : SIC) (h : S.NoFiveObstruction) (a : Label)
    (power : ∀ i j, T.triple a i j ^ 2 = S.triple a i j ^ 2) :
    S.EquivalentVia T 1 := S.labelled_of_five_exclusion T h a power

example (S : SIC) (h : S.NoFiveObstruction) (a : Label) :
    S.squaredMark a = S.orientedField := S.field_of_five_exclusion h a

example {F : Type} [Field F] [CharP F 2] (u v a b : Fin 7 → F) (c : F)
    (orth : ∑ i, u i * v i = 0)
    (eq : ∀ i j, u i * b j + b i * u j + a i * v j + v i * a j +
      c * (u i ^ 2 * v j ^ 2 + v i ^ 2 * u j ^ 2) = if i = j then 0 else 1) :
    False := Dyadic.divided_block_impossible u v a b c orth eq

example {F ι : Type} [Field F] (u v b d : ι → F) (i j : ι)
    (hu : u i ≠ 0) (ind : u i * v j - u j * v i ≠ 0)
    (diag : ∀ k, u k * b k + d k * v k = 0)
    (alt : ∀ k l, u k * b l + d k * v l + (u l * b k + d l * v k) = 0)
    (x y : ι) : u x * b y + d x * v y = 0 :=
  Dyadic.first_quotient_zero u v b d i j hu ind diag alt x y

example {R F : Type} [CommRing R] [IsDomain R] [NeZero (2 : R)]
    [Field F] [CharP F 2] [DecidableEq F] (φ : R →+* F)
    (ker : ∀ x, φ x = 0 → (2 : R) ∣ x)
    (G : Matrix (Fin 7) (Fin 7) R)
    (fact : ∃ U : Matrix (Fin 7) (Fin 3) R, ∃ V : Matrix (Fin 3) (Fin 7) R, G = U * V)
    (diag : ∀ i, G i i = 2)
    (opp : ∀ i j, i ≠ j → G i j + G j i + 2 * G i j * G j i = 2)
    (r s : Fin 7) (nz : φ (G r s) ≠ 0)
    (binary : ∀ j, φ (G r j) = 0 ∨ φ (G r j) = φ (G r s)) :
    (∑ i, if φ (G r i) = 0 then φ (G i s) else 0) = 0 :=
  Dyadic.binary_row_balance φ ker G fact diag opp r s nz binary

example {R ι : Type} [CommRing R] [IsDomain R] [NeZero (2 : R)]
    (s : Finset ι) (a : ι → R)
    (lo : (4 : R) ∣ ∑ i ∈ s, (1 + 2 * a i))
    (hi : (8 : R) ∣ ∑ i ∈ s, (1 + 2 * a i) ^ 2) :
    (8 : R) ∣ (s.card : R) :=
  Dyadic.constant_pole_digit s a lo hi

example {F : Type} [Field F] [CharP F 2] (p q a b u v : Fin 7 → F)
    (bin : ∀ i, q i ^ 2 = q i)
    (eq : ∀ i j, p i * a j + a i * p j + q i * b j + b i * q j +
      u i * v j + v i * u j + (p i ^ 2 * q j ^ 2 + q i ^ 2 * p j ^ 2) =
      if i = j then 0 else 1) :
    (∑ i, p i * (1 - q i)) = 0 :=
  Dyadic.binary_direction_sum p q a b u v bin eq

example : Dyadic.HalfExcluded := Dyadic.half_excluded
example : Dyadic.SevenExcluded := Dyadic.seven_excluded

example (w : Fin 16 → Fin 16 → ℤ) (skew : ∀ i j, w i j = -w j i)
    (cap : ∀ i j k, Dyadic.chordTriangle w i j k ≤ 2) :
    ∀ a b c d, Dyadic.chordQuad w a b c d ≤ 4 :=
  Dyadic.chord_quad_bound skew cap

section BinaryEdges
open Dyadic Finset
variable {R F K : Type} [CommRing R] [IsDomain R] [NeZero (2:R)]
  [Field F] [CharP F 2] [Field K] [CharZero K]

-- The conclusion uses the original matrix with no common partition input.
example (φ : R →+* F) (ker : ∀ z, φ z = 0 → (2:R) ∣ z)
    (units : ∀ z, φ z ≠ 0 → IsUnit z)
    (f : R →+* K) (inj : Function.Injective f)
    (T : Matrix (Fin 16) (Fin 16) K) (q : K) (sq : q ^ 2 = 5)
    (rank : T.rank ≤ 4) (diag : ∀ i, T i i = q)
    (opp : ∀ i j, i ≠ j → T i j * T j i = 1)
    (i j k : Fin 16) (ij : i ≠ j) (jk : j ≠ k) (ik : i ≠ k)
    (y z : Fin 16 → R) (u v : R)
    (hy : ∀ x, f (y x) = edge T q i j x) (hz : ∀ x, f (z x) = edge T q j k x)
    (by' : BinaryValues φ y u) (bz : BinaryValues φ z v) :
    (∀ x, φ (y x) * φ (z x) = 1) ∧ (∀ x, ∃ d : R, f d = edge T q k i x ∧ φ d = 1) := by
  obtain ⟨_,p,r,_⟩ := binary_incidence φ ker units f inj T q sq rank diag opp
    i j k ij jk ik y z u v hy hz by' bz
  exact ⟨p,r⟩

-- The two halves are allowed to live in a ramified local ring.
example (φ : R →+* F) (units : ∀ z, φ z ≠ 0 → IsUnit z)
    (f : R →+* K) (inj : Function.Injective f)
    (T : Matrix (Fin 16) (Fin 16) K) (q : K) (sq : q ^ 2 = 5)
    (rank : T.rank ≤ 4) (diag : ∀ i, T i i = q)
    (opp : ∀ i j, i ≠ j → T i j * T j i = 1)
    (i j k : Fin 16) (ij : i ≠ j) (jk : j ≠ k) (ik : i ≠ k)
    (s t r l : Finset (Fin 16))
    (ds : Disjoint s t) (us : s ∪ t = univ) (dr : Disjoint r l) (ur : r ∪ l = univ)
    (hi : i ∈ s) (hj : j ∈ s) (hj' : j ∈ r) (hk : k ∈ r) (nt : t.Nonempty) (nl : l.Nonempty)
    (u v : R) (du : φ u ≠ 1) (dv : φ v ≠ 1) (nu : φ u ≠ 0) (nv : φ v ≠ 0)
    (a b c d : Fin 16 → R)
    (ha : ∀ x ∈ s, f (1+2*a x) = edge T q i j x)
    (hb : ∀ x ∈ t, f (u*(1+2*b x)) = edge T q i j x)
    (hc : ∀ x ∈ r, f (1+2*c x) = edge T q j k x)
    (hd : ∀ x ∈ l, f (v*(1+2*d x)) = edge T q j k x) :
    s = r ∧ t = l ∧ φ u * φ v = 1 := by
  obtain ⟨p,q',e,_⟩ := incident_split φ units f inj T q sq rank diag opp i j k ij jk ik
    s t r l ds us dr ur hi hj hj' hk nt nl u v du dv nu nv a b c d ha hb hc hd
  exact ⟨p,q',e⟩

example (φ : R →+* F) (ker : ∀ z, φ z = 0 → (2:R) ∣ z)
    (units : ∀ z, φ z ≠ 0 → IsUnit z)
    (f : R →+* K) (inj : Function.Injective f)
    (T : Matrix (Fin 16) (Fin 16) K) (q : K) (sq : q ^ 2 = 5)
    (rank : T.rank ≤ 4) (diag : ∀ i, T i i = q)
    (opp : ∀ i j, i ≠ j → T i j * T j i = 1)
    (i j : Fin 16) (b : Binary φ f T q i j) :
    ∃ s : Finset (Fin 16), s.card = 8 ∧
      ∀ x, Binary φ f T q i x ∨ Binary φ f T q j x → x ∈ s :=
  (binary_component φ ker units f inj T q sq rank diag opp i j b).2.2.2

end BinaryEdges

section ComponentBound
open Dyadic Finset
variable {R F K : Type} [CommRing R] [IsDomain R] [NeZero (2:R)]
  [Field F] [CharP F 2] [Field K] [CharZero K]

-- Pole exclusion does not assume comparability of divisibility.
example (φ : R →+* F) (ker : ∀ z, φ z = 0 → (2:R) ∣ z)
    (units : ∀ z, φ z ≠ 0 → IsUnit z)
    (f : R →+* K) (inj : Function.Injective f)
    (T : Matrix (Fin 16) (Fin 16) K) (q : K) (sq : q ^ 2 = 5)
    (rank : T.rank ≤ 4) (diag : ∀ i, T i i = q)
    (opp : ∀ i j, i ≠ j → T i j * T j i = 1)
    (i j : Fin 16) (b : Binary φ f T q i j)
    (p : Fin 6 → Fin 16) (hp : Function.Injective p)
    (inside : ∀ a, Binary φ f T q i (p a) ∨ Binary φ f T q j (p a))
    (pole : ∃ k x, i ≠ k ∧ k ≠ x ∧ i ≠ x ∧ ∀ v, f v ≠ edge T q i k x) : False :=
  no_six_at_pole φ ker units f inj T q sq rank diag opp i j b p hp inside pole

-- In a valuation ring no pole hypothesis is needed.
example (φ : R →+* F) (ker : ∀ z, φ z = 0 → (2:R) ∣ z)
    (units : ∀ z, φ z ≠ 0 → IsUnit z)
    (f : R →+* K) (inj : Function.Injective f)
    (T : Matrix (Fin 16) (Fin 16) K) (q : K) (sq : q ^ 2 = 5)
    (rank : T.rank ≤ 4) (diag : ∀ i, T i i = q)
    (opp : ∀ i j, i ≠ j → T i j * T j i = 1)
    (comp : ∀ a b : R, a ∣ b ∨ b ∣ a)
    (i j : Fin 16) (b : Binary φ f T q i j)
    (p : Fin 6 → Fin 16) (hp : Function.Injective p)
    (inside : ∀ a, Binary φ f T q i (p a) ∨ Binary φ f T q j (p a)) : False :=
  binary_no_six φ ker units f inj T q sq rank diag opp comp i j b p hp inside

example (φ : R →+* F) (ker : ∀ z, φ z = 0 → (2:R) ∣ z)
    (units : ∀ z, φ z ≠ 0 → IsUnit z)
    (f : R →+* K) (inj : Function.Injective f)
    (T : Matrix (Fin 16) (Fin 16) K) (q : K) (sq : q ^ 2 = 5)
    (rank : T.rank ≤ 4) (diag : ∀ i, T i i = q)
    (opp : ∀ i j, i ≠ j → T i j * T j i = 1)
    (comp : ∀ a b : R, a ∣ b ∨ b ∣ a)
    (i j : Fin 16) (b : Binary φ f T q i j)
    (s : Finset (Fin 16))
    (vertices : ∀ x, x ∈ s ↔ Binary φ f T q i x ∨ Binary φ f T q j x) :
    s.card ≤ 5 :=
  (binary_size_five φ ker units f inj T q sq rank diag opp comp i j b s vertices).2.2.2

end ComponentBound

section BoundaryCertificate
open SIC

-- This is exactly the vanishing hypothesis at the minimum local cutoff.
example :
    ¬ (∀ (A : Finset Label) (f : Window 2661 → ZMod 3), WindowEquations 0 2661 f →
      (∀ B ⊂ A, (0:Label) ∈ B → ∀ u : Window 2661, LivesOn B u.val → f u = 0) →
      ∀ w : Window 2661, LocalTarget 0 A w.val → f w = 0) :=
  first_local_test_fails

example {a : Label} {g : List Letter → ZMod 3}
    (h : OddMoments a g) (D : ℕ) : ShortMoves a D (fun w => g w.val) :=
  h.short_moves D

example : ∃ f : Window 2661 → ZMod 3, WindowEquations 0 2661 f ∧ ¬ ShortMoves 0 2661 f :=
  short_moves_strict

end BoundaryCertificate

section SixRecognition

example (S T : SIC) (fs : S.FullSpark4) (h : 7 ≤ (S.common T).card) :
    ∃ σ : Equiv.Perm Label, ∀ i, S.P i = T.P (σ i) :=
  Seven.seven_common S T fs h

example (S : SIC) :
    ∃ (t : Six.I → Label) (i j : Label), Six.away t i ∧ Six.away t j ∧
      Six.jac (Six.measure S t) (S.v i) ≠ Six.jac (Six.measure S t) (S.v j) :=
  Six.different_values S

example (S : SIC) (fs : S.FullSpark4) :
    ∃ B : Finset Label, B.card = 6 ∧
      (∀ T : SIC, B ⊆ S.common T → ∃ σ : Equiv.Perm Label, ∀ i, S.P i = T.P (σ i)) ∧
      ∀ a ∈ B, (S.IsStandard ↔ ∃ τ : Equiv.Perm Label,
        ∀ i ∈ B.erase a, ∀ j ∈ B.erase a, i < j →
          S.triple a i j = star (S.triple (τ a) (τ i) (τ j))) :=
  Six.six_reduction S fs

end SixRecognition

section FiveRecognition

example (S T : SIC) (t : Six.I → Label) (h : Five.regularTest S t)
    (agree : Five.base t ⊆ S.common T) : 7 ≤ (S.common T).card :=
  Five.reach_seven S T t h agree

example (S : SIC) (fs : S.FullSpark4) (t : Six.I → Label) (h : Five.regularTest S t)
    (a : Label) (ha : a ∈ Five.base t) :
    ((Five.base t).erase a).card = 4 ∧
    (S.IsStandard ↔ ∃ τ : Equiv.Perm Label,
      ∀ i ∈ (Five.base t).erase a, ∀ j ∈ (Five.base t).erase a, i < j →
        S.triple a i j = star (S.triple (τ a) (τ i) (τ j))) :=
  Five.six_entries S fs t h a ha

end FiveRecognition

section FlowRecognition

example (S : SIC) (fs : S.FullSpark4) :
    (∀ B : Finset Label, B.card = 6 → ∀ a ∈ B, ∀ w, Flow.small B a w →
      Flow.moment S B a w = star (Flow.moment S B a w)) ↔ S.IsStandard :=
  Flow.real_iff_standard S fs

example (S : SIC) (fs : S.FullSpark4) (base : Flow.low S) (ns : ¬ S.IsStandard) :
    ∃ B : Finset Label, B.card = 6 ∧ Six.determines S B ∧
      ∀ a ∈ B, ∃ w, Flow.small B a w ∧ 7 ≤ w.length ∧ w.length ≤ 1155 ∧
        Flow.moment S B a w ≠ star (Flow.moment S B a w) :=
  Flow.outstanding S fs base ns

end FlowRecognition

section FlowWidthReview

example (S : SIC) (fs : S.FullSpark4) (base : Flow.low S) (shape : Flow.profiles S) :
    (∀ B : Finset Label, B.card = 6 → ∀ a ∈ B, ∀ w, Flow.small B a w →
      7 ≤ w.length → w.length ≤ 653 →
        Flow.moment S B a w = star (Flow.moment S B a w)) ↔ S.IsStandard :=
  Flow.cut_iff S fs base shape

end FlowWidthReview

section EdgeRecognition

example (S : SIC) :
    (∃ w : Label → Label → ℝ, (∀ a b, w a b = w b a) ∧
      (∃ a b, a ≠ b ∧ w a b ≠ 0) ∧
      ∀ a b k, a ≠ b → a ≠ k → b ≠ k →
        Link.cut (Link.x S a b k) * (w a b - Link.x S a b k * w b k) = 0)
      ↔ S.IsStandard := Link.kernel_iff S

example (S : SIC) : Link.energy S = 0 ↔ S.IsStandard := Link.energy_iff S

example (S : SIC) : 0 < Link.energy S ↔ ¬ S.IsStandard := Link.positive_iff S

end EdgeRecognition

section OneMark

example (S : SIC) (a : Label) :
    (∀ b, a ≠ b → Link.weight S a b * (Link.weight S a b - Link.mass) = 0) ∧
    (∀ b, a ≠ b → (∑ k ∈ Link.away a b,
      ((Link.x S a b k)^3 - Link.g * Link.x S a b k) * Link.weight S a k) =
        (2 * Link.peak 1 - Link.slope) * Link.weight S a b + Link.slope * Link.mass)
      ↔ S.IsStandard := Link.one_mark_iff S a

example (S : SIC) (a : Label) : Link.localEnergy S a = 0 ↔ S.IsStandard :=
  Link.local_iff S a

example (S : SIC) (a : Label) : Link.rationalTest S a ↔ S.IsStandard :=
  Link.rational_iff S a

example : ∃ R : Reciprocal ℂ (1/5), ∀ a b, a ≠ b →
    (Link.polyWeight R.gram a b).re < -3 ∧
    Link.polyWeight R.gram a b * (Link.polyWeight R.gram a b - (Link.mass : ℂ)) ≠ 0 ∧
    ∀ S : SIC, Link.polyWeight R.gram a b ≠ (Link.weight S a b : ℂ) :=
  Link.reciprocal_obstruction

end OneMark

section AnchorReview

example (S : SIC) (h : Anchor.Evidence S) : S.IsStandard := h.standard

example (S : SIC) (h : Anchor.Evidence S) :
    S.WeylCovariant ∧ Nat.card S.symmetryGroup = 48 :=
  ⟨h.standard.weyl,h.standard.order⟩

example : Nonempty Anchor.Data.Kernels := ⟨Anchor.Data.kernels⟩

example (g : Anchor.Slots.Reduction) (h : Anchor.Data.DiagonalEntries) (S : SIC) :
    S.IsStandard := Anchor.Data.via_diagonal g h S

example (g : Anchor.Slots.Reduction) (h : Anchor.Data.DiagonalEntries)
    (v : Fin 16 → Fin 4 → ℂ) (c : ℝ)
    (unit : ∀ i, overlap (v i) (v i) = 1)
    (ang : ∀ i j, i ≠ j → Complex.normSq (overlap (v i) (v j)) = c)
    (dist : ∀ i j, i ≠ j → ∀ z : ℂ, v j ≠ z • v i) :
    c = 1/5 ∧ ∃ (σ : Equiv.Perm Label) (U : Mat), U.conjTranspose * U = 1 ∧
      ∀ i, ∃ z : ℂ, Complex.normSq z = 1 ∧ U.mulVec (v i) = z • standard.v (σ i) := by
  have hc := distinct_angle v c unit ang dist
  exact ⟨hc, Anchor.Data.via_diagonal g h ⟨v,unit,fun i j e => (ang i j e).trans hc⟩⟩

example (g : Anchor.Slots.Reduction) (h : Anchor.Measure.Remaining) (S : SIC) :
    S.IsStandard := Anchor.Measure.standard g h S

example (p : Anchor.Replay.Pending) (S : SIC) :
    S.IsStandard := p.standard S

example (p : Anchor.Replay.Pending)
    (v : Fin 16 → Fin 4 → ℂ) (c : ℝ)
    (unit : ∀ i, overlap (v i) (v i) = 1)
    (ang : ∀ i j, i ≠ j → Complex.normSq (overlap (v i) (v j)) = c)
    (dist : ∀ i j, i ≠ j → ∀ z : ℂ, v j ≠ z • v i) :
    c = 1/5 ∧ ∃ (σ : Equiv.Perm Label) (U : Mat), U.conjTranspose * U = 1 ∧
      ∀ i, ∃ z : ℂ, Complex.normSq z = 1 ∧ U.mulVec (v i) = z • standard.v (σ i) := by
  have hc := distinct_angle v c unit ang dist
  exact ⟨hc, p.standard ⟨v,unit,fun i j e => (ang i j e).trans hc⟩⟩

example : Sic4.Working.Unrestricted := Sic4.Working.unrestricted

example (v : Fin 16 → Fin 4 → ℂ) (c : ℝ)
    (unit : ∀ i, overlap (v i) (v i) = 1)
    (ang : ∀ i j, i ≠ j → Complex.normSq (overlap (v i) (v j)) = c)
    (dist : ∀ i j, i ≠ j → ∀ z : ℂ, v j ≠ z • v i) :
    c = 1/5 ∧ ∃ (σ : Equiv.Perm Label) (U : Mat), U.conjTranspose * U = 1 ∧
      ∀ i, ∃ z : ℂ, Complex.normSq z = 1 ∧ U.mulVec (v i) = z • standard.v (σ i) :=
  Sic4.Working.sixteen_lines v c unit ang dist

end AnchorReview

open Lean in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  -- Check each named entry, reusing already audited dependencies.
  let env ← getEnv
  let mut seen : CollectAxioms.State := {}
  for decl in #[``SIC.P_idem, ``SIC.P_hermitian, ``SIC.tr_pair, ``SIC.independent,
                ``SIC.basis, ``SIC.coordinates, ``SIC.tight, ``SIC.second_moment,
                ``SIC.fixed_trace, ``SIC.fixed_normSq, ``count_dichotomy,
                ``SIC.projective_involution_free, ``SIC.scalar_of_fixes_all, ``SIC.unitary_involution_free,
                ``SIC.projector_action, ``SIC.ray_involution_free, ``SIC.ray_involution_traceless,
                ``standard_symmetry_order, ``standard_weyl_covariant, ``SIC.symmetry_bounds,
                ``SIC.third_orbit_polynomial, ``SIC.standard_of_third, ``SIC.standard_of_involution,
                ``SIC.standard_of_symmetry, ``SIC.single_symmetry, ``SIC.symmetry_dichotomy,
                ``SIC.standard_iff_real, ``SIC.standard_iff_anti, ``SIC.standard_iff_weyl,
                ``SIC.automatic_covariance_iff, ``SIC.projective_symmetry, ``SIC.recognition,
                ``SIC.exceptional, ``SIC.uniqueness_iff_symmetry, ``SIC.marked_obstruction,
                ``SIC.twelve_common, ``SIC.ten_common, ``Reciprocal.forced_angle,
                ``standard_J, ``SIC.IsStandard.J_value, ``SIC.J_bounds,
                ``harmonicResidual_pos, ``SIC.J_lower_of_harmonics,
                ``SIC.harmonic51_nonneg, ``SIC.harmonic42_nonneg, ``SIC.J_lower,
                ``SIC.J_compressed_lower, ``SIC.J_upper_of_pair_compression,
                ``SIC.no_anticommuting, ``SIC.all_involution_lifts_commute, ``SIC.extended_count,
                ``Reciprocal.gram_iff, ``Reciprocal.gram_rank, ``Reciprocal.characteristic,
                ``equiangular_symmetry, ``distinct_angle, ``SIC.orientedMark_eq,
                ``SIC.realTripleField_eq, ``SIC.oriented_finrank, ``SIC.sqrt_five_mem,
                ``SIC.no_real_oriented, ``SIC.oriented_totally_imaginary,
                ``Reciprocal.cartan_triangle, ``Reciprocal.cartan_contraction,
                ``Reciprocal.cartan_diameter_two, ``Reciprocal.cartan_recovery,
                ``Reciprocal.equilibrium_row, ``Reciprocal.common_tangent, ``Reciprocal.row_scale,
                ``Reciprocal.equilibrium_line, ``Reciprocal.equilibrium_recovery,
                ``SIC.preserves_iff_extended, ``SIC.standard_iff_equilibrium,
                ``Marked.level_sum, ``Marked.descent_units,
                ``Marked.pair_product, ``Marked.fiber_dependence, ``Marked.pencil_square,
                ``Marked.normalized_switch, ``Marked.positive_moments,
                ``Marked.singleton_coefficient,
                ``Defect.class_pairing, ``Defect.opposite_classes,
                ``Defect.pair_constraints, ``Defect.pivot_unique, ``Defect.recover_pair,
                ``Power.parameter_unique, ``Power.column_ratio, ``Power.product_rank,
                ``Power.tensor_entry, ``Power.tensor_obstruction,
                ``TwoAnchor.skew_square, ``TwoAnchor.one_slot,
                ``TwoAnchor.graph_product, ``TwoAnchor.determinant_scale,
                ``TwoAnchor.equal_level, ``TwoAnchor.orientation_power,
                ``EdgeLevels.singleton_phase, ``EdgeLevels.incompatible_levels,
                ``EdgeLevels.five_level_exclusion,
                ``Triangles.projection_zero, ``Triangles.scalar_matrix,
                ``ThreeSpace.principal_blocks, ``ThreeSpace.odd_factor,
                ``ThreeSpace.two_weights, ``ThreeSpace.cyclic_sum,
                ``ThreeSpace.swap_norm, ``ThreeSpace.odd_obstruction,
                ``SixLevels.moment_polynomial, ``SixLevels.incompatible,
                ``SixLevels.reciprocal, ``SixLevels.two_signs,
                ``ThreeSpace.hollow_cut, ``ThreeSpace.exchange_root,
                ``FiveDoubles.sum_pairs, ``FiveDoubles.evaluation,
                ``FiveDoubles.collision, ``EdgeField.rank_transfer,
                ``EdgeField.singleton_choice, ``EdgeField.split_skew,
                ``EdgeField.square_trace,
                ``TriangleCount.incidence, ``TriangleCount.triples,
                ``TriangleCount.link,
                ``DoubleReduction.derivative_product, ``DoubleReduction.reciprocal_quartic,
                ``DoubleReduction.pair_products, ``DoubleReduction.weighted_mean,
                ``DoubleReduction.exceptional, ``DoubleReduction.negative_ratio,
                ``DoubleReduction.bezout_one, ``DoubleReduction.bezout_two,
                ``PairedRanks.two_ratios,
                ``PairedRanks.sign_square,
                ``PairedRanks.trace_compression,
                ``PairedRanks.hankel,
                ``PairedRanks.invariant_diagonal,
                ``PairedRanks.inverse_derivative,
                ``PairedRanks.pencil,
                ``PairedRanks.geometric_moments,
                ``PairedRanks.missing_middle,
                ``PairedRanks.paired_root,
                ``PairedRanks.paired_ratio,
                ``LevelSwaps.separate,
                ``LevelSwaps.scales,
                ``LevelSwaps.discriminant,
                ``LevelSwaps.opposite_signs,
                ``LevelSwaps.both_signs,
                ``LevelSwaps.outside,
                ``PrincipalDescent.split_alphabet,
                ``PrincipalDescent.companion_norm,
                ``PrincipalDescent.triangle_alphabet,
                ``PrincipalDescent.minor_square,
                ``PrincipalDescent.isolate_square,
                ``PrincipalDescent.diagonal_square,
                ``PrincipalDescent.six_in_eleven,
                ``PrincipalDescent.trace_determinant,
                ``PrincipalDescent.cycle_root,
                ``PrincipalDescent.merged_weight,
                ``PrincipalDescent.remaining_weight,
                ``SIC.chartGram_mem,
                ``SIC.chart_triple,
                ``SIC.chart_eq_iff,
                ``SIC.finite_physical_of_chart,
                ``SIC.valuation_at_variable,
                ``SIC.polynomial_sequence,
                ``SIC.lift_sequence,
                ``SIC.finite_coordinate_of_no_pole,
                ``SIC.finite_chart_of_no_pole,
                ``SIC.finite_physical_of_no_pole,
                ``SIC.triangle_pole_of_infinite,
                ``PoleMoments.size_bound,
                ``PoleMoments.component_moments,
                ``PoleMoments.dyad_moments,
                ``PoleMoments.leading_component_size,
                ``PoleMoments.middle_moments,
                ``PolePartition.Core.fourRectangles,
                ``PolePartition.twoComponentReduction,
                ``PolePartition.fourBlocks_of_rank,
                ``PolePartition.FourBlocks.card_bounds,
                ``SIC.normalizeAt_mem,
                ``SIC.normalizeAt_eq_iff,
                ``SIC.finite_chart_iff_finite_classes,
                ``SIC.algebraic_of_no_pole,
                ``SIC.algebraic_triple_of_no_pole,
                ``SIC.valuation_extension,
                ``SIC.reciprocal_extension,
                ``SIC.noPole_of_closed,
                ``SIC.noPole_iff_no_critical,
                ``SIC.critical_of_infinite,
                ``SIC.finiteness_of_no_critical,
                ``SIC.StrictLeading.component_card,
                ``SIC.StrictLeading.active_core,
                ``SIC.StrictLeading.rank_alternative,
                ``PoleCycles.strictGauge,
                ``PoleCycles.activeSupport,
                ``PoleCycles.critical_of_least,
                ``PoleCycles.triangleToLeading,
                ``PoleCycles.realMaximum,
                ``PoleCycles.divisibleMaximum,
                ``PoleCycles.triangle_rank,
                ``PoleCycles.quadrangle_rank,
                ``PoleCycles.rank_three_partition,
                ``PoleReduction.polarized_gram,
                ``PoleReduction.Gauge.reduced_moments,
                ``PoleReduction.Gauge.oriented,
                ``PoleReduction.Gauge.leading_minor,
                ``PoleReduction.Gauge.restricted_moments,
                ``PoleReduction.Gauge.leading_rank_le,
                ``PoleReduction.Gauge.leading_submatrix_rank_le,
                ``PoleScale.divisible,
                ``PoleScale.gram_skew,
                ``PoleScale.triangle_weight,
                ``PoleScale.realize,
                ``PoleScale.critical_matrix,
                ``SevenMark.two_marks,
                ``SevenMark.fixed_square,
                ``SevenMark.ninth_to_eighty_first,
                ``SIC.StrictLeading.rank_three_blocks,
                ``SIC.StrictLeading.extract_parts,
                ``SIC.StrictLeading.core_rank_four,
                ``SIC.StrictLeading.rank_four,
                ``SIC.StrictLeading.active_dyads,
                ``SIC.rank_four_of_infinite,
                ``PoleClass.Part.balance,
                ``PoleClass.Balanced.good,
                ``PoleClass.Connect.reverse,
                ``PoleClass.Connect.one_good,
                ``PoleClass.Good.incoming,
                ``PoleClass.Good.outgoing,
                ``PoleClass.Connect.not_both,
                ``PoleClass.no_three,
                ``PoleTwoDyads.card_bound,
                ``PoleTwoDyads.card_le_three,
                ``PoleTwoDyads.card_le_eight,
                ``PoleBorder.hollow_eq_zero,
                ``PoleBorder.border_rank,
                ``PoleBorder.unscale,
                ``PoleCut.det_block,
                ``PoleCut.cut,
                ``PoleCut.all_or_all,
                ``PoleFourierForm.column_form,
                ``PoleFourierForm.row_form,
                ``PolePartition.threeBlocks_of_rank,
                ``PolePartition.ThreeBlocks.card_bounds,
                ``PolePartition.ThreeBlocks.ranks,
                ``FourierTail.three_poles,
                ``FourierTail.one_side,
                ``FourierTail.two_sites,
                ``FourierTail.mixed_identity,
                ``FourierTail.integral_of_mixed,
                ``FourierTail.Neutral.integral,
                ``FourierTail.Neutral.count,
                ``FourierTail.no_five,
                ``FourierTail.exterior_moment,
                ``FourierTail.reduce_exterior,
                ``FourierTail.Interior.tail_moment,
                ``FourierTail.Interior.endpoint_bound,
                ``FourierTail.no_cover,
                ``FourierTail.exterior_hit,
                ``FourierTail.no_adjacent,
                ``FourierTail.no_adjacent_gauge,
                ``FourierFinite.radical_minor,
                ``FourierFinite.equal_coordinates,
                ``FourierFinite.weight_count,
                ``FourierKernel.neutral,
                ``FourierScalars.mixed_discrepancy,
                ``FourierScalars.mixed_obstruction,
                ``FourierScalars.c_ne_nat,
                ``FourierScalars.d_ne_nat,
                ``FourierPair.pair_rank_eq,
                ``FourierPair.off_block,
                ``FourierPair.some_mode,
                ``FourierProfiles.separated_endpoint,
                ``FourierPivot.pivot,
                ``FourierPivot.scaledRectRank,
                ``FourierPivot.rescale,
                ``PoleSquare.det_square,
                ``PoleSquare.square_cut,
                ``PoleClass.no_scaled_edge,
                ``PoleClass.Circuit.test,
                ``PoleClass.Circuit.back_bounded,
                ``PoleClass.Circuit.front_pole,
                ``PoleClass.Circuit.one_good,
                ``PoleClass.Circuit.opposite_edge,
                ``PoleClass.Circuit.opposite_good,
                ``PoleClass.Circuit.impossible,
                ``PolePartition.cyclic_four_of_no_triangle,
                ``PolePartition.fourBlocks_of_no_triangle,
                ``SIC.StrictLeading.four_parts,
                ``SIC.StrictLeading.no_four,
                ``SIC.StrictLeading.core_triangle,
                ``SIC.StrictLeading.triangle,
                ``SIC.StrictLeading.no_two_component,
                ``SIC.StrictLeading.weight_triple,
                ``SIC.StrictLeading.max_triple,
                ``SIC.triangle_of_infinite,
                ``PoleClass.Part.good_of_minor,
                ``PoleClass.Good.neighbor_bound,
                ``PolePartition.triangle_residual,
                ``PolePartition.colors_of_residual,
                ``PolePartition.tripartite_of_no_quad,
                ``PolePartition.tripartite_size,
                ``SIC.StrictLeading.opposite_class,
                ``SIC.StrictLeading.no_tripartite_minor,
                ``SIC.StrictLeading.core_quadrangle,
                ``SIC.StrictLeading.quadrangle,
                ``SIC.StrictLeading.no_split,
                ``SIC.cycles_of_infinite,
                ``PolePartition.sink_core,
                ``PolePartition.restrict_rank,
                ``PolePartition.outgoing_of_saturated,
                ``PolePartition.row_split_moments,
                ``PolePartition.FourBlocks.transposed,
                ``PolePartition.Restrictions.transposed,
                ``PolePartition.Restrictions.sink,
                ``PolePartition.Restrictions.inner,
                ``PolePartition.Restrictions.row_stable,
                ``PolePartition.Restrictions.col_stable,
                ``PolePartition.Restrictions.proper,
                ``PolePartition.Restrictions.full_iff,
                ``PolePartition.moments_of_dyad_split,
                ``PolePartition.Restrictions.at_least_two,
                ``PolePartition.Restrictions.no_chain,
                ``SIC.StrictLeading.principal_four,
                ``SIC.StrictLeading.restrictions,
                ``SIC.StrictLeading.rank_stable,
                ``SIC.StrictLeading.piece_bounds,
                ``DyadSplit.rank_merge,
                ``DyadSplit.atom_rank,
                ``DyadSplit.factors_of_mem,
                ``DyadSplit.merge,
                ``DyadSplit.Tree.gather,
                ``DyadSplit.Tree.insert_atom,
                ``DyadSplit.decompose,
                ``DyadSplit.split_of_excess,
                ``DyadSplit.flatten_split,
                ``DyadSplit.sandwich_dim,
                ``DyadSplit.sandwich_sep,
                ``DyadSplit.deletion_totals,
                ``DyadSplit.count_budget,
                ``DyadSplit.mixed_four_budget,
                ``DyadSplit.Assembly.count,
                ``DyadSplit.Assembly.plane,
                ``DyadSplit.uniform_interface,
                ``DyadSplit.Frame.uniform_pair,
                ``DyadSplit.Frame.split_of_uniform,
                ``DyadSplit.Frame.isotropic,
                ``DyadSplit.seven_rank,
                ``DyadSplit.Frame.coords_low,
                ``DyadSplit.Frame.span_low,
                ``DyadSplit.mandatory_split,
                ``DyadSplit.MixedPlane.cross_mem,
                ``DyadSplit.MixedPlane.normal,
                ``DyadSplit.kernel_span,
                ``DyadSplit.kernel_flat,
                ``DyadSplit.MixedPlane.wings,
                ``DyadSplit.MixedPlane.independent,
                ``DyadSplit.void_pair,
                ``DyadSplit.both_independent,
                ``DyadSplit.void_both,
                ``DyadSplit.void_hit,
                ``DyadSplit.MixedPlane.impossible,
                ``PolePartition.Restrictions.no_shared,
                ``SIC.StrictLeading.piece,
                ``SIC.StrictLeading.assembly,
                ``SIC.StrictLeading.alternatives,
                ``SIC.StrictLeading.splits,
                ``SIC.StrictLeading.mixed,
                ``SIC.mixed_of_infinite,
                ``SIC.StrictLeading.impossible,
                ``SIC.no_critical,
                ``SIC.no_pole,
                ``SIC.global_finiteness,
                ``SIC.finite_chart,
                ``SIC.algebraic_triple,
                ``SIC.finite_labelled,
                ``SIC.integral_three,
                ``SIC.units_three,
                ``SIC.scaled_units_three,
                ``SIC.specialize_three,
                ``SIC.triple_units_three,
                ``SIC.common_place_three,
                ``SIC.physical_three,
                ``SIC.finite_ternary_chart,
                ``SIC.uniform_period,
                ``SIC.finite_field_descent,
                ``SIC.noPoleThree_of_closed,
                ``SIC.reduce_three,
                ``SIC.exists_place_three,
                ``PoleClass.Part.ternaryWeight,
                ``PoleClass.Good.ternaryOut,
                ``PoleClass.Good.ternaryIn,
                ``Ternary.exterior_value,
                ``Ternary.tail_moment,
                ``Ternary.no_finite,
                ``Ternary.no_pole_pair,
                ``Ternary.no_five_tails,
                ``Ternary.hit_bound,
                ``Ternary.pair_rank,
                ``Ternary.some_constant,
                ``Ternary.no_adjacent_gauge,
                ``PoleMoments.size_bounds,
                ``DyadSplit.odd_budget,
                ``DyadSplit.odd_plane,
                ``DyadSplit.odd_exclusion,
                ``SIC.StrictLeading.exclude,
                ``SIC.first_difference,
                ``SIC.lift_unique,
                ``SIC.symmetry_iff_reduced,
                ``Walsh.standard_three,
                ``Walsh.modelChart_covariant,
                ``Walsh.phaseChar_inj,
                ``Walsh.block_rigidity,
                ``Walsh.Cert.inverse_product,
                ``Walsh.Cert.chart_eval,
                ``Walsh.ternary_cert,
                ``Walsh.model_rigid,
                ``Walsh.all_reference_models,
                ``SIC.standard_iff_reference,
                ``SIC.standard_iff_rigid_symmetry,
                ``Walsh.model_sign,
                ``SIC.physical_sign,
                ``Walsh.modelGram_mem,
                ``Walsh.lift_model,
                ``Walsh.physical_model,
                ``SIC.reference_unique_lift,
                ``SIC.physical_lift_iff,
                ``SIC.reference_period,
                ``SIC.four_dvd_uniform_period,
                ``SIC.standard_image_card,
                ``SIC.reference_cube,
                ``SIC.reference_card,
                ``SIC.asymmetric_orbits,
                ``SIC.asymmetric_marks,
                ``SIC.chart_lower,
                ``SIC.chart_lower_of_nonstandard,
                ``SIC.pointed_lower_of_nonstandard,
                ``SIC.uniqueness_of_pointed_bound,
                ``SIC.word_separates,
                ``SIC.short_word_maximum,
                ``SIC.finrank_of_residue_test,
                ``SIC.orbit_injective,
                ``SIC.residue_word_relation,
                ``SIC.residue_equations,
                ``SIC.pointed_word_bound,
                ``SIC.uniqueness_of_word_test,
                ``SIC.balanced_maximum,
                ``SIC.letter_bound,
                ``SIC.half_length,
                ``SIC.copy_move,
                ``SIC.odd_obstruction,
                ``SIC.prime_obstruction,
                ``SIC.window_finite,
                ``SIC.uniqueness_of_window,
                ``SIC.dephase_triangleRatio,
                ``SIC.triangleRatio_faces,
                ``SIC.TriangleSigns.twoGraph,
                ``SIC.TriangleSigns.dephased,
                ``SIC.edgePhaseProduct_eq,
                ``SIC.trianglePhase_pow_sixteen,
                ``SIC.triangleRatio_cocycle,
                ``SIC.triangleRatio_pow_sixteen,
                ``SIC.dephase_overlap_pow_sixteen,
                ``SIC.GoodEdge.symm,
                ``SIC.phase_changes_sum,
                ``SIC.zero_subsum_bounds,
                ``SIC.signs_of_connected,
                ``SIC.phase_sign_fixed,
                ``SIC.phase_power_descent,
                ``SIC.complex_descent,
                ``SIC.phase_field_of_connected,
                ``SIC.balanced_of_shortest,
                ``SIC.InitialMoment.independent,
                ``SIC.divisor_maximum,
                ``SIC.divisor_concentration,
                ``SIC.degree_of_product,
                ``SIC.support_of_product,
                ``SIC.sparse_odd_obstruction,
                ``SIC.sparse_prime_obstruction,
                ``SIC.uniqueness_of_sparse_window,
                ``SIC.common_rank_bound,
                ``SIC.common_rows_rank,
                ``SIC.flip_cross,
                ``SIC.no_four_flip,
                ``SIC.rank_one_rectangle,
                ``SIC.rank_two_flips_impossible,
                ``SIC.sign_gram_unique,
                ``SIC.dephase_trianglePhase,
                ``SIC.adjacent_marks,
                ``SIC.squares_at_good_pair,
                ``SIC.phase_field_of_good_pair,
                ``SIC.raw_phase_map,
                ``SIC.raw_fixed_rows,
                ``SIC.oriented_of_rows,
                ``SIC.squaredMark_eq,
                ``SIC.sqrt_five_in_squares,
                ``SIC.FullSpark4.pivot,
                ``SIC.sign_pair_rank,
                ``SIC.flip_energy,
                ``SIC.SignPair.diamond,
                ``SIC.SignPair.clique_bound,
                ``SIC.sign_directed_lt,
                ``SIC.SignPair.agreements,
                ``SIC.SignPair.unique,
                ``SIC.FullSpark4.one_row,
                ``SIC.FullSpark4.one_good_edge,
                ``SIC.FullSpark4.squaredMark_eq,
                ``SIC.standard_iff_square_pair,
                ``SIC.FullSpark4.standard_iff_square_edge,
                ``SIC.FullSpark4.standard_iff_marked_squares,
                ``SIC.EdgeSelection.select,
                ``SIC.four_on_edge,
                ``SIC.seven_generators,
                ``SIC.FullSpark4.four_generators,
                ``SIC.square_degree,
                ``SIC.square_index,
                ``SIC.FullSpark4.square_index,
                ``SIC.minimal_odd_obstruction,
                ``SIC.OddMoments.rename,
                ``SIC.OddMoments.clear_ne,
                ``SIC.OddMoments.small,
                ``SIC.OddMoments.contract_one,
                ``SIC.OddMoments.contract_two,
                ``SIC.OddMoments.double_kill,
                ``SIC.OddMoments.pack,
                ``SIC.OddMoments.last_labels,
                ``SIC.local_obstruction,
                ``SIC.uniqueness_of_local_window,
                ``SIC.polar_cut,
                ``SIC.flip_polar,
                ``SIC.flip_size,
                ``SIC.flip_four_labels,
                ``SIC.flip_four,
                ``SIC.real_sign_prescribed,
                ``SIC.real_quartet_detects,
                ``SIC.flip_quartet,
                ``SIC.flip_distance,
                ``SIC.flip_flat_span,
                ``SIC.flip_flat,
                ``SIC.SignPair.changes_sub,
                ``SIC.SignPair.changes_live,
                ``SIC.SignPair.anchor_ratio,
                ``SIC.SignPair.common_changes,
                ``SIC.SignPair.small_union,
                ``SIC.SignPair.changes_fiber,
                ``SIC.SignPair.same_or_disjoint,
                ``SIC.SignPair.at_least_five,
                ``SIC.SignPair.few_five,
                ``SIC.SignPair.many_changes,
                ``SIC.SignPair.strict_energy,
                ``SIC.SignPair.rigid,
                ``SIC.one_row,
                ``SIC.one_good_edge,
                ``SIC.raw_fixed_one,
                ``SIC.oriented_of_row,
                ``SIC.squaredMark_eq_of_good,
                ``SIC.squares_from_mark,
                ``SIC.standard_of_squares,
                ``SIC.edge_separation,
                ``SIC.every_edge_separated,
                ``SIC.standard_iff_square_edge,
                ``SIC.standard_iff_marked_squares,
                ``SIC.standard_iff_edge_gap,
                ``SIC.triple_square_mem,
                ``SIC.squaredMark_independent,
                ``SIC.reference_generators,
                ``SIC.reference_field_of_pair,
                ``SIC.reference_field_of_square,
                ``SIC.standard_squares,
                ``SIC.polar_minimum,
                ``SIC.polar_parts,
                ``SIC.signs_of_fixed_squares,
                ``SIC.mixedColumn_ne,
                ``SIC.moved_polar,
                ``SIC.SignAction.comp,
                ``SIC.moved_comp,
                ``SIC.same_moved,
                ``SIC.moved_exact,
                ``SIC.generator_of_outside,
                ``SIC.outside_count,
                ``SIC.single_generator,
                ``SIC.quadratic_square_index,
                ``SIC.power_from_edges,
                ``SIC.descent_from_generators,
                ``SIC.descent_from_squares,
                ``SIC.descent_from_good,
                ``SIC.one_radical,
                ``SIC.power_degree,
                ``SIC.edge_cyclic,
                ``SIC.signed_image,
                ``SIC.moving_embedding,
                ``SIC.realize_reciprocal,
                ``SIC.square_fiber_moved,
                ``SIC.square_fiber_outside,
                ``SIC.square_fiber_unique,
                ``SIC.physical_sign_image,
                ``SIC.two_square_classes,
                ``SIC.signs_of_marked_squares,
                ``SIC.TriangleSigns.corner_imaginary,
                ``SIC.TriangleSigns.face_true,
                ``SIC.TriangleSigns.face_false,
                ``SIC.TriangleSigns.face_parity,
                ``SIC.TriangleSigns.rich_skew,
                ``SIC.TriangleSigns.homogeneous_five,
                ``SIC.squares_homogeneous_five,
                ``SIC.face_rank_real_zero,
                ``SIC.marked_square_alternative,
                ``SIC.labelled_of_five_exclusion,
                ``SIC.field_of_five_exclusion,
                ``SIC.edges_of_five_exclusion,
                ``SIC.symmetry_of_five_exclusion,
                ``SIC.standard_of_five_exclusion,
                ``SIC.iota_power_descent,
                ``SIC.edge_field_dichotomy,
                ``SIC.oriented_of_squares_and_edges,
                ``SIC.edge_product_raw,
                ``SIC.mem_edgeProductField,
                ``SIC.edgeProductField_le,
                ``SIC.even_edge_degrees,
                ``SIC.mapped_edge_product,
                ``SIC.signs_over_edges,
                ``SIC.descent_with_iota,
                ``SIC.edgeExtension_le_iota,
                ``SIC.edge_index_le_two,
                ``SIC.chart_avoids_two_thirds,
                ``SIC.chart_minor_nonneg,
                ``SIC.skew_chart,
                ``SIC.skew_unique_extension,
                ``SIC.SkewSet.inter_le_two,
                ``Walsh.Cert.recover_code,
                ``Walsh.Cert.squareCode_rigid,
                ``Walsh.Cert.squareCode_first,
                ``Walsh.square_action_of_mem,
                ``Walsh.SquareAction.mul,
                ``Walsh.SquareAction.codes,
                ``Walsh.SquareAction.mem,
                ``SIC.labelled_standard_squares,
                ``TwoGraph.face_cap,
                ``TwoGraph.mem_candidates,
                ``TwoGraph.mixed,
                ``TwoGraph.other,
                ``TwoGraph.candidates_cap,
                ``TwoGraph.candidates_dual,
                ``TwoGraph.mem_triangles,
                ``TwoGraph.mem_quartets,
                ``TwoGraph.lift_count,
                ``TwoGraph.per_face,
                ``TwoGraph.edge_sum,
                ``TwoGraph.per_color,
                ``TwoGraph.corner_lower,
                ``TwoGraph.corner_bound,
                ``TwoGraph.off_center,
                ``TwoGraph.extension_lower,
                ``TwoGraph.many_corners,
                ``TwoGraph.quartet_sum,
                ``TwoGraph.many_rich,
                ``TwoGraph.tight_quartet,
                ``TwoGraph.rich_overlap,
                ``Dyadic.first_quotient_zero,
                ``Dyadic.shifted_independent,
                ``Dyadic.reverse_product,
                ``Dyadic.divided_block_impossible,
                ``Dyadic.log_second_sums,
                ``Dyadic.three_value_product,
                ``Dyadic.no_three_coordinates,
                ``Dyadic.incompatible_unit_ratios,
                ``Dyadic.three_ratios_repeat,
                ``Dyadic.constant_pole_digit,
                ``Dyadic.binary_direction_sum,
                ``Dyadic.triple_sum_mod_four,
                ``Dyadic.first_quotient_binary_sum,
                ``Dyadic.binary_row_balance,
                ``Dyadic.exterior_heights,
                ``Dyadic.missing_ab_weights,
                ``Dyadic.near_balance,
                ``Dyadic.chord_triangle_bound,
                ``Dyadic.chord_quad_bound,
                ``Dyadic.chord_quad_faces,
                ``Dyadic.chord_quad_distinct,
                ``Dyadic.chord_reduction,
                ``Dyadic.chord_normalized,
                ``Dyadic.chord_gauge_exists,
                ``Dyadic.corner_nonzero,
                ``Dyadic.divide_rank_one,
                ``Dyadic.integral_factor,
                ``Dyadic.half_excluded,
                ``Dyadic.half_entries,
                ``Dyadic.half_factor,
                ``Dyadic.evaluate_half,
                ``Dyadic.half_pivot,
                ``Dyadic.lift_pivot,
                ``Dyadic.interpolate_scaled,
                ``Dyadic.marked_rank,
                ``Dyadic.middle_sum_ne,
                ``Dyadic.order_three_of_profiles,
                ``Dyadic.seven_excluded,
                ``Dyadic.seven_contacts,
                ``Dyadic.seven_first,
                ``Dyadic.seven_eval,
                ``Dyadic.seven_pivot,
                ``Dyadic.seven_sum_impossible,
                ``Dyadic.order_two_obstruction,
                ``Dyadic.edge_chain_corrected,
                ``Dyadic.edge_chain,
                ``Dyadic.adjacent_moments,
                ``Dyadic.adjacent_div,
                ``Dyadic.biclique,
                ``Dyadic.binary_lifts,
                ``Dyadic.binary_incidence,
                ``Dyadic.binary_symm,
                ``Dyadic.binary_component,
                ``Dyadic.complementary,
                ``Dyadic.cell_square,
                ``Dyadic.masks_coincide,
                ``Dyadic.closing_lift,
                ``Dyadic.no_common_split,
                ``Dyadic.two_counts,
                ``Dyadic.cycle_const,
                ``Dyadic.sum_square_pairs,
                ``Dyadic.sum_sq_mod,
                ``Dyadic.reverse_deviation,
                ``Dyadic.residue_sq_ne,
                ``Dyadic.sum_halves,
                ``Dyadic.divided_moments,
                ``Dyadic.edge_moments,
                ``Dyadic.extend_values,
                ``Dyadic.incident_split,
                ``Dyadic.endpoint_zero,
                ``Dyadic.reverse_lift,
                ``Dyadic.mask_square,
                ``Dyadic.eight_of_residue,
                ``Dyadic.mixed_square,
                ``Dyadic.mask_lift,
                ``Dyadic.pairs_map,
                ``Dyadic.pairs_congr,
                ``Dyadic.pairs_add,
                ``Dyadic.pairs_shift,
                ``Dyadic.partition_moments,
                ``Dyadic.even_join,
                ``Dyadic.triangle_pairs,
                ``Dyadic.binary_reverse,
                ``Dyadic.select_dot,
                ``Dyadic.select_edge,
                ``Dyadic.selector,
                ``Dyadic.triangle_digits,
                ``Dyadic.skew_cross,
                ``Dyadic.skew_delta,
                ``Dyadic.skew_square,
                ``Dyadic.two_edge,
                ``Dyadic.binary_size_five,
                ``Dyadic.five_data,
                ``Dyadic.five_integral,
                ``Dyadic.no_six_at_pole,
                ``Dyadic.marked_diag,
                ``Dyadic.marked_opposite,
                ``Dyadic.marked_columns,
                ``Dyadic.marked_internal,
                ``Dyadic.contact_border,
                ``Dyadic.five_border,
                ``Dyadic.five_contacts,
                ``Dyadic.five_extend,
                ``Dyadic.alternating_minor,
                ``Dyadic.five_first,
                ``Dyadic.marked_array_rank,
                ``Dyadic.pole_minor,
                ``Dyadic.four_minor,
                ``Dyadic.five_pick,
                ``Dyadic.pole_factor,
                ``Dyadic.pole_twice,
                ``Dyadic.five_pole,
                ``Dyadic.five_residual,
                ``Dyadic.residual_zero,
                ``Dyadic.five_residue,
                ``Dyadic.five_second,
                ``Dyadic.five_wedge,
                ``Dyadic.five_total,
                ``Dyadic.five_trace,
                ``Dyadic.five_zero,
                ``Dyadic.binary_no_six,
                ``Dyadic.seven_flat,
                ``Dyadic.seven_link,
                ``Dyadic.seven_pairs,
                ``Dyadic.seven_second,
                ``Dyadic.seven_trace,
                ``SIC.reverse_twice,
                ``SIC.boundary_perm,
                ``SIC.boundary_rev,
                ``SIC.boundary_support,
                ``SIC.boundary_degree,
                ``SIC.boundary_shape,
                ``SIC.boundary_one,
                ``SIC.boundary_window,
                ``SIC.OddMoments.clear_factor,
                ``SIC.OddMoments.short_moves,
                ``SIC.star_move,
                ``SIC.short_star_zero,
                ``SIC.short_moves_strict,
                ``SIC.uniqueness_of_short_window,
                ``SIC.star_minor,
                ``SIC.star_length,
                ``SIC.star_mem,
                ``SIC.star_minimal,
                ``SIC.star_target,
                ``SIC.OddMoments.star_vanish,
                ``SIC.boundary_dead,
                ``SIC.first_window_gap,
                ``SIC.first_local_test_fails,
                ``Seven.third_equal,
                ``Seven.seven_common,
                ``Seven.spread,
                ``Seven.fill_triples,
                ``Seven.identify,
                ``Seven.three,
                ``Seven.silent_of_pair,
                ``Seven.silent_all,
                ``Seven.reverse,
                ``Seven.lin_star,
                ``Seven.mixed,
                ``Seven.extract,
                ``Seven.two,
                ``Seven.meeting,
                ``Seven.zero_column,
                ``Seven.fill,
                ``Six.align_gram,
                ``Six.det_cubic,
                ``Six.delta_scale,
                ``Six.delta_cubic,
                ``Six.equal_on_roots,
                ``Six.common_jacobian,
                ``Six.force_common,
                ``Six.cubic_compare,
                ``Six.delta_first,
                ``Six.delta_last,
                ``Six.delta_value,
                ``Six.is_root,
                ``Six.both_roots,
                ``Six.different_values,
                ``Six.one_replacement,
                ``Six.determining_six,
                ``Six.standard_iff_six,
                ``Six.pair_swap,
                ``Six.pair_zero_of_kernel,
                ``Six.exchange,
                ``Six.jac_hit,
                ``Six.jac_sum,
                ``Six.rs,
                ``Six.left_dot,
                ``Six.right_dot,
                ``Six.dot_block,
                ``Six.border_scale,
                ``Six.border_cross,
                ``Six.term_symm,
                ``Six.term_diag,
                ``Six.term_off,
                ``Six.mirror_of_triples,
                ``Six.standard_matches,
                ``Six.one_test,
                ``Six.standard_iff_triples,
                ``Six.missing_mirror,
                ``Six.rephase,
                ``SIC.residual_two_design,
                ``SIC.dual_pair,
                ``Six.mixed_second,
                ``Six.ten_iff,
                ``Six.ten_test,
                ``Six.six_reduction,
                ``Six.mem_slots,
                ``Six.outside,
                ``Six.active_injective,
                ``Six.six_labels,
                ``Six.six_test,
                ``Six.standard_of_mirror,
                ``Six.mirror_of_standard,
                ``Six.transport,
                ``Six.transverse,
                ``Six.term_cubic,
                ``Six.vary_one,
                ``Five.value_combine,
                ``Five.jet_combine,
                ``Five.boundary_combine,
                ``Five.seven_of_certificate,
                ``Five.determines_of_certificate,
                ``Five.correction,
                ``Five.corrected_sum,
                ``Five.corrected_diag,
                ``Five.corrected_off,
                ``Five.extend_common,
                ``Five.vanish_extra,
                ``Five.value_orth,
                ``Five.base_residual,
                ``Five.on_list,
                ``Five.at_boundary,
                ``Five.common_jet,
                ``Five.killed,
                ``Five.killed_boundary,
                ``Five.killed_self,
                ``Five.linear_factor,
                ``Five.kr,
                ``Five.ks,
                ``Five.coord_dot,
                ``Five.pol_dot,
                ``Five.root_insert,
                ``Five.border_change,
                ``Five.border_copy,
                ``Five.at_row,
                ``Five.border_sum,
                ``Five.row_pol,
                ``Five.weighted_sums,
                ``Five.weighted_comm,
                ``Five.quart_first,
                ``Five.variation,
                ``Five.factor,
                ``Five.common_count,
                ``Five.residual_spans,
                ``Five.vanish_eight,
                ``Five.reach_seven,
                ``Five.five_determines,
                ``Five.six_entries,
                ``Five.obstruction,
                ``Five.row_swap,
                ``Five.row_linear,
                ``Five.certificate_direct,
                ``Flow.diag,
                ``Flow.reverse,
                ``Flow.digon,
                ``Flow.one_path,
                ``Flow.two_paths,
                ``Flow.five_minor,
                ``Flow.five_minor_weighted,
                ``Flow.raw_difference,
                ``Flow.real_iff_standard,
                ``Flow.split_test,
                ``Flow.outstanding,
                ``Flow.standard_zero,
                ``Flow.label_lift,
                ``Flow.copy_count,
                ``Flow.table_count,
                ``Flow.table_pair,
                ``Flow.short,
                ``Flow.missing_nonzero,
                ``Flow.missing_short,
                ``Flow.six_witness,
                ``Flow.cap_four,
                ``Flow.five_pair_cap,
                ``Flow.cap_five,
                ``Flow.cap_six,
                ``Flow.profile_length,
                ``Flow.cut_iff,
                ``Flow.abs_add_abs,
                ``Flow.diamond_compare,
                ``Flow.diamond_card,
                ``Flow.diamond_aux_card,
                ``Flow.diamond_translate,
                ``Flow.laurent_add,
                ``Flow.laurent_independent,
                ``Flow.laurent_bound,
                ``Link.link_gap,
                ``Link.link_one,
                ``Link.link_angles,
                ``Link.standard_block,
                ``Link.cut_zero,
                ``Link.cut_one,
                ``Link.transfer,
                ``Link.internal,
                ``Link.external,
                ``Link.g_sq,
                ``Link.g_pos,
                ``Link.g_lt_one,
                ``Link.palette_counts,
                ``Link.palette_pair,
                ``Link.below_one,
                ``Link.penalty_nonneg,
                ``Link.penalty_eq,
                ``Link.residual_nonneg,
                ``Link.residual_zero,
                ``Link.residual_of_rows,
                ``Link.equations.allowed,
                ``Link.equations.standard,
                ``Link.singular.transfer,
                ``Link.kernel_iff,
                ``Link.real_code,
                ``Link.common_one,
                ``Link.allowed.two,
                ``Link.triangle_standard,
                ``Link.weight_transfer,
                ``Link.weight_standard,
                ``Link.standard_sum,
                ``Link.row_identity,
                ``Link.energy_nonneg,
                ``Link.energy_iff,
                ``Link.positive_iff,
                ``Link.away_card,
                ``Link.phase_normSq,
                ``Link.phase_cyclic,
                ``Link.phase_reverse,
                ``Link.x_cyclic,
                ``Link.x_swap,
                ``Link.x_swap_left,
                ``Link.sum_x,
                ``Link.sum_x_sq,
                ``Link.x_self,
                ``Link.sum_x_mul_all,
                ``Link.sum_x_mul,
                ``Link.phase_one,
                ``Link.fan_identity,
                ``Link.fan_prod,
                ``Link.standard_fan,
                ``Link.WalshCheck.tabulate,
                ``Link.WalshCheck.valQ_add,
                ``Link.WalshCheck.valQ_mul,
                ``Link.WalshCheck.valR_add,
                ``Link.WalshCheck.valR_neg,
                ``Link.WalshCheck.valR_mul,
                ``Link.WalshCheck.valC_add,
                ``Link.WalshCheck.valC_neg,
                ``Link.WalshCheck.valC_mul,
                ``Link.WalshCheck.valC_star,
                ``Link.WalshCheck.val_vec,
                ``Link.WalshCheck.val_twist,
                ``Link.WalshCheck.val_entry,
                ``Link.WalshCheck.val_cube,
                ``Link.WalshCheck.val_total,
                ``Link.WalshCheck.scaling,
                ``Link.WalshCheck.val_triple,
                ``Link.WalshCheck.val_count,
                ``Link.WalshCheck.lhs_value,
                ``Link.WalshCheck.rhs_value,
                ``Link.cubic_standard,
                ``Link.mass_pos,
                ``Link.slope_ne,
                ``Link.peak_row,
                ``Link.action_sum,
                ``Link.balance.variance,
                ``Link.binary.weight_eq,
                ``Link.balance.row,
                ``Link.flip_exists,
                ``Link.local_nonnegative,
                ``Link.local_zero,
                ``Link.local_iff,
                ``Link.reciprocal_obstruction,
                ``Link.peak_top,
                ``Link.peak_eq,
                ``Link.peak_quartet,
                ``Link.star_quartet,
                ``Link.testPair_eq,
                ``Link.testTerm_eq,
                ``Link.testGoal_eq,
                ``Link.rational_iff,
                ``Link.upper_cube,
                ``Link.physical_bound,
                ``Link.twist_entries,
                ``Link.scaled_raw,
                ``Link.scaled_weight,
                ``Link.root_pos,
                ``Link.root_standard,
                ``Link.mem_live,
                ``Link.balance.three,
                ``Link.binary.action_eq,
                ``Link.balance.standard,
                ``Link.action_transfer,
                ``Link.binary_of_standard,
                ``Link.balance_of_standard,
                ``Link.one_mark_iff,
                ``Link.failing_edge,
                ``Link.polyX_eq,
                ``Link.polyWeight_eq,
                ``Link.twist_x,
                ``Link.twist_weight,
                ``Link.PeakCheck.at_zero,
                ``Link.standard_peak,
                ``Link.allowed_weight,
                ``Link.card_three,
                ``Anchor.Table.expand,
                ``Anchor.Step.transfer,
                ``Anchor.RowValue.apply,
                ``Anchor.Evidence.standard,
                ``Anchor.cycle,
                ``Anchor.Matches.move,
                ``Anchor.Chain.same_phase,
                ``Anchor.reference_equation,
                ``Anchor.Chain.equation,
                ``Anchor.chain_standard,
                ``Anchor.transfer_rows,
                ``Anchor.reconstruct,
                ``Anchor.parameter_zero,
                ``Anchor.frobeniusSq_le_trace_sq,
                ``Anchor.rounded_lower,
                ``Anchor.direction_eq_zero,
                ``Anchor.phi_add_swap,
                ``Anchor.weight_eq,
                ``Anchor.supported_of_sum,
                ``Anchor.orbit_cover,
                ``Anchor.Data.reference_entry,
                ``Anchor.Data.identity,
                ``Anchor.Graph.delta_minor,
                ``Anchor.Graph.scaled_distinct,
                ``Anchor.Graph.delta_digons,
                ``Anchor.Graph.delta_two_paths,
                ``Anchor.Graph.delta_small,
                ``Anchor.Elim.Minor.vanish,
                ``Anchor.Elim.Third.identity,
                ``Anchor.Slots.Run.good,
                ``Anchor.Elim.Tape.span,
                ``Anchor.Slots.Reduction.span,
                ``Anchor.Correction.correct,
                ``Anchor.Correction.correct_for_dyadic,
                ``Anchor.Data.ranks_checked,
                ``Anchor.Data.tested,
                ``Anchor.Conv.dot,
                ``Anchor.Data.den_divides,
                ``Anchor.Round.Integral.gram_eq,
                ``Anchor.Data.full0,
                ``Anchor.Data.full1,
                ``Anchor.Data.full2,
                ``Anchor.Data.standard_of_grams,
                ``Anchor.Data.sixteen,
                ``Anchor.Data.via_checks,
                ``Anchor.Slots.Concrete.First.result,
                ``Anchor.Data.values_le,
                ``Anchor.Data.scales_checked,
                ``Anchor.Data.exact_norm,
                ``Anchor.Diag.direction_eq_zero,
                ``Anchor.Diag.diagonal_error,
                ``Anchor.Data.gram_of_diagonal,
                ``Anchor.Data.diag_condition,
                ``Anchor.Data.diag_trunc,
                ``Anchor.Diag.Test.shrink,
                ``Anchor.DiagDigits.residual,
                ``Anchor.DiagDigits.B_norm,
                ``Anchor.DiagDigits.A_total,
                ``Anchor.DiagDigits.row_good,
                ``Anchor.Data.from_entries,
                ``Anchor.Data.via_diagonal,
                ``Anchor.Data.via_direct,
                ``Anchor.Measure.total_ok,
                ``Anchor.Data.param416_ok,
                ``Anchor.Data.a416_ok,
                ``Anchor.Data.measure_size,
                ``Anchor.Measure.shrink,
                ``Anchor.Measure.stripe_sum,
                ``Anchor.Measure.lookup_ok,
                ``Anchor.Measure.symmetric,
                ``Anchor.Measure.unpack,
                ``Anchor.Measure.block7,
                ``Anchor.Measure.block8,
                ``Anchor.Measure.block9,
                ``Anchor.Measure.block10,
                ``Anchor.Measure.block11,
                ``Anchor.Measure.standard,
                ``Anchor.Measure.column0_0,
                ``Anchor.Replay.GraphTrace.output_good,
                ``Anchor.Replay.GraphTrace.Ready.good,
                ``Anchor.Replay.GraphTrace.maps_verified,
                ``Anchor.Replay.GraphTrace.cachedCheck_eq,
                ``Anchor.Replay.GraphTrace.ready3392,
                ``Anchor.Replay.GraphTrace.page1062,
                ``Anchor.Replay.Patterns.cache_ok,
                ``Anchor.Replay.Patterns.sound,
                ``Anchor.Replay.Roots.five_sound,
                ``Anchor.Replay.Roots.allQuery,
                ``Anchor.Replay.Roots.allMinor,
                ``Anchor.Replay.Queries.request_lt,
                ``Anchor.Replay.Queries.identity,
                ``Anchor.Replay.Linear.checkedBank,
                ``Anchor.Replay.Linear.checkedQueries,
                ``Anchor.Replay.Linear.reduce,
                ``Anchor.Replay.Linear.reduceRows,
                ``Anchor.Replay.Checks.span,
                ``Anchor.Replay.Pending.checks,
                ``Anchor.Replay.Pending.standard,
                ``SIC.raw_adjacent_marks,
                ``Sic4.Anchor.Replay.GraphTrace.all_nodes,
                ``Sic4.Anchor.Replay.Roots.checkedQuery,
                ``Sic4.Anchor.Replay.Roots.checkedMinor,
                ``Sic4.Anchor.Measure.assembled,
                ``Sic4.Anchor.Replay.completed,
                ``Sic4.Anchor.Replay.classification,
                ``Sic4.Working.unrestricted,
                ``Sic4.Working.sixteen_lines,
                ``Sic4.finite_equiangular] do
    unless (env.checked.get.find? decl).isSome do
      throwError "Missing declaration {decl}"
    let (_, next) := ((CollectAxioms.collect decl).run env).run seen
    seen := next
    let bad := seen.axioms.filter fun a => !allowed.contains a
    unless bad.isEmpty do
      throwError "{decl} depends on unexpected axioms {bad}"
    logInfo m!"OK {decl}"
  logInfo m!"Axioms across the named declarations: {seen.axioms}"

-- Check every declaration defined in every imported Sic4 module, including
-- private proofs and generated helpers. Share the visited set over the closure.
open Lean in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let env ← getEnv
  let mut st : CollectAxioms.State := {}
  let mut num := 0
  let mut modules : NameSet := {}
  for (name, _) in env.constants do
    let some idx := env.getModuleIdxFor? name | continue
    let mod := env.header.moduleNames[idx.toNat]!
    unless (`Sic4).isPrefixOf mod || mod.toString.startsWith "AnchorMeasureNext" ||
        ["JoinMeasures", "FullClassification", "Targets"].contains mod.toString do continue
    modules := modules.insert mod
    num := num + 1
    let (_, next) := ((CollectAxioms.collect name).run env).run st
    st := next
    let bad := st.axioms.filter fun a => !allowed.contains a
    unless bad.isEmpty do
      throwError "{name} depends on unexpected axioms {bad}"
  if num == 0 then throwError "No local declarations inspected"
  unless modules.toList.length == 2829 do throwError "Missing modules in the complete audit"
  logInfo m!"OK all {num} local declarations in {modules.toList.length} modules with declarations, including private and generated ones. Axioms {st.axioms}"

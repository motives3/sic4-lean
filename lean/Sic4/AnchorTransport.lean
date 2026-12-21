import Sic4.AnchorPositions
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! Working in the gauge of the first vertex leaves only the middle
transition with a nontrivial multiplier. A joint expansion follows from
two real Gram equalities and injectivity on three reference row sets. -/
noncomputable section
namespace Sic4.Anchor
open Link Finset

set_option maxHeartbeats 2200000
set_option maxRecDepth 3700

variable {n m k : ℕ}

def Agreement (d : Rows n) (S : SIC) : Prop :=
  realGram (values d S) = realGram (values d standard)

def Restriction (d : Rows n) (ix : Fin k → Fin n) :=
  (basisValues d).submatrix ix id

def Independent (d : Rows n) (ix : Fin k → Fin n) : Prop :=
  Function.Injective (Restriction d ix).mulVec

/-- Only the restricted reference matrix has to be tested. -/
theorem Independent.left {d : Rows n} {ix : Fin k → Fin n} (h : Independent d ix) :
    ∃ Q : Matrix BasisLabels (Fin n) ℂ, Q * basisValues d = 1 := by
  have inj : Function.Injective (basisValues d).toLin' := by
    intro x y he
    apply h
    funext j
    exact congrFun he (ix j)
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective _
    (LinearMap.ker_eq_bot.mpr inj)
  refine ⟨g.toMatrix',?_⟩
  have e := congrArg LinearMap.toMatrix' hg
  rwa [LinearMap.toMatrix'_comp, LinearMap.toMatrix'_toLin', LinearMap.toMatrix'_id] at e

def Expansion (d : Rows n) (S : SIC) (p : Triple) (u : Coeff) : Prop :=
  ∀ i, (d i).val S p = ∑ j, (d i).val standard (orbitReps j) * u j

theorem Agreement.expand {d : Rows n} {S : SIC} (h : Agreement d S)
    {ix : Fin k → Fin n} (ind : Independent d ix) (p : Triple) :
    ∃ u, Expansion d S p u := by
  obtain ⟨Q,hQ⟩ := ind.left
  let t : Table n := ⟨values d S, values d standard, basisValues d,
    covered d, conjugates_covered d, Q, hQ, h⟩
  obtain ⟨a,rfl⟩ := sample_bijective.surjective p
  exact ⟨t.coeff a,fun i => t.expand i a⟩

theorem Expansion.weights {d : Rows n} {r : RowIds n} (pos : Positions d r)
    {S : SIC} {p : Triple} {u : Coeff} (e : Expansion d S p u) :
    ((weight S p.a p.b : ℂ) = ∑ j,
      (weight standard (orbitReps j).a (orbitReps j).b : ℂ) * u j) ∧
    ((weight S p.b p.c : ℂ) = ∑ j,
      (weight standard (orbitReps j).b (orbitReps j).c : ℂ) * u j) := by
  obtain ⟨a,rfl⟩ := sample_bijective.surjective p
  have linear (l : Fin n → ℝ) :
      (∑ i, (l i : ℂ) * values d S i a) =
      ∑ j, (∑ i, (l i : ℂ) * basisValues d i j) * u j := by
    change (∑ i, (l i : ℂ) * (d i).val S (sample a)) =
      ∑ j, (∑ i, (l i : ℂ) * (d i).val standard (orbitReps j)) * u j
    simp only [e _, mul_sum, sum_mul, mul_assoc]
    exact sum_comm
  have hr : HasRows standard r (basisValues d) orbitReps :=
    (pos.present standard).reindex orbitSamples
  constructor
  · rw [← (pos.present S).weight_ab a]
    simp_rw [← hr.weight_ab]
    apply linear
  · rw [← (pos.present S).weight_bc a]
    simp_rw [← hr.weight_bc]
    apply linear

structure Join (n m k : ℕ) where
  src : Fin k → Fin n
  dst : Fin k → Fin m

theorem Join.fixed (j : Join n m k) {d : Rows n} {f : Rows m}
    (pairs : ∀ i, f (j.dst i) = d (j.src i))
    (inj : Independent d j.src) {S : SIC} {p : Triple} {u v : Coeff}
    (hu : Expansion d S p u) (hv : Expansion f S p v) : u = v := by
  apply inj
  funext i
  have eq := hv (j.dst i)
  simp only [pairs, hu _] at eq
  exact eq

theorem Join.turn (j : Join n m k) {d : Rows n} {f : Rows m}
    (pairs : ∀ i, f (j.dst i) = (d (j.src i)).next)
    (inj : Independent d j.src) {S : SIC} {p : Triple} {u v : Coeff}
    (hu : Expansion d S p u) (hv : Expansion f S p v) (a : BasisLabels) :
    tau standard (orbitReps a) * v a = tau S p * u a := by
  apply Matches.move (n := k) (u := u) (v := v)
    (z := fun j => tau standard (orbitReps j)) (s := tau S p) _ a
  refine ⟨fun i j' => (d (j.src i)).val standard (orbitReps j'), inj, fun i => ?_⟩
  have eq := hv (j.dst i)
  simp only [pairs, Diagram.val_next, hu _] at eq
  rw [eq]
  exact sum_congr rfl fun _ _ => by rw [mul_comm _ (tau _ _)]

theorem recognize {d : Rows n} {f : Rows m} {r : RowIds n}
    (pos : Positions d r) {k₀ k₁ k₂ : ℕ}
    (j₀ : Join n m k₀) (j₁ : Join m m k₁) (j₂ : Join m n k₂)
    (p₀ : ∀ i, (f (j₀.dst i)).swap = d (j₀.src i))
    (p₁ : ∀ i, f (j₁.dst i) = (f (j₁.src i)).swap.next)
    (p₂ : ∀ i, d (j₂.dst i) = f (j₂.src i))
    (i₀ : Independent d j₀.src) (i₁ : Independent (Diagram.swap ∘ f) j₁.src)
    (i₂ : Independent f j₂.src)
    {S : SIC} (h : Agreement d S) (hf : Agreement f S) : S.IsStandard := by
  have hs : Agreement (Diagram.swap ∘ f) S := by
    unfold Agreement
    rw [swap_gram,swap_gram]
    exact hf
  have live := (pos.present S).supported (pos.present standard)
    sample_bijective.surjective h
  refine equations.standard ?_ live
  intro a b c ab ac bc
  let p : Triple := ⟨a,b,c,ab,ac,bc⟩
  obtain ⟨u,hu⟩ := h.expand i₀ p
  obtain ⟨v,hv⟩ := hs.expand i₁ p
  obtain ⟨w,hw⟩ := hf.expand i₂ p
  have h₀ := j₀.fixed p₀ i₀ hu hv
  have h₂ := j₂.fixed p₂ i₂ hw hu
  subst v w
  have ph := j₁.turn p₁ i₁ hv hw
  obtain ⟨l,r'⟩ := hu.weights pos
  change cut (x S p.a p.b p.c) * (weight S p.a p.b -
    x S p.a p.b p.c * weight S p.b p.c) = 0
  apply Complex.ofReal_injective
  push_cast
  rw [l,r',mul_sum,← sum_sub_distrib,mul_sum]
  refine sum_eq_zero fun j _ => ?_
  by_cases nz : u j = 0
  · simp [nz]
  have same : x S p.a p.b p.c =
      x standard (orbitReps j).a (orbitReps j).b (orbitReps j).c :=
    congrArg Complex.re (mul_right_cancel₀ nz (ph j)).symm
  rw [same]
  have e := congrArg Complex.ofReal (reference_equation (orbitReps j))
  push_cast at e
  linear_combination u j * e

end Sic4.Anchor

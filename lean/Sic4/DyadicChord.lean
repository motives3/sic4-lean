import Mathlib.Data.Fin.Basic
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.Linarith

/-! Splitting a directed quadrangle along each of its two chords. -/
namespace Sic4.Dyadic

def chordTriangle (w : Fin 16 → Fin 16 → ℤ) (a b c : Fin 16) : ℤ :=
  w a b + w b c + w c a

def chordQuad (w : Fin 16 → Fin 16 → ℤ) (a b c d : Fin 16) : ℤ :=
  w a b + w b c + w c d + w d a

def chordGauge (w : Fin 16 → Fin 16 → ℤ) (p : Fin 16 → ℚ) (i j : Fin 16) : ℚ :=
  (w i j : ℚ) + p j - p i

variable {w : Fin 16 → Fin 16 → ℤ} {a b c d : Fin 16}

private theorem repeated_triangle (skew : ∀ i j, w i j = -w j i)
    (rep : a = b ∨ b = c ∨ a = c) : chordTriangle w a b c = 0 := by
  unfold chordTriangle
  rcases rep with h|h|h
  · subst b
    have := skew a a
    have := skew a c
    omega
  · subst c
    have := skew b b
    have := skew a b
    omega
  · subst c
    have := skew a a
    have := skew a b
    omega

/-- It suffices to check the triangle bound on three distinct labels. -/
theorem chord_triangle_bound (skew : ∀ i j, w i j = -w j i)
    (cap : ∀ i j k, i ≠ j → j ≠ k → i ≠ k → chordTriangle w i j k ≤ 2) :
    ∀ i j k, chordTriangle w i j k ≤ 2 := by
  intro i j k
  by_cases rep : i = j ∨ j = k ∨ i = k
  · rw [repeated_triangle skew rep]
    decide
  exact cap i j k (fun h => rep (.inl h)) (fun h => rep (.inr (.inl h)))
    (fun h => rep (.inr (.inr h)))

/-- The diagonal terms cancel even for a walk with repeated vertices. -/
theorem chord_quad_bound (skew : ∀ i j, w i j = -w j i)
    (cap : ∀ i j k, chordTriangle w i j k ≤ 2) :
    ∀ i j k l, chordQuad w i j k l ≤ 4 := by
  intro i j k l
  have first := cap i j k
  have second := cap k l i
  have := skew k i
  unfold chordTriangle at first second
  unfold chordQuad
  omega

/-- At total weight four, both decompositions into triangles are sharp. -/
theorem chord_quad_faces (skew : ∀ i j, w i j = -w j i)
    (cap : ∀ i j k, chordTriangle w i j k ≤ 2)
    (eq : chordQuad w a b c d = 4) :
    chordTriangle w a b c = 2 ∧ chordTriangle w b c d = 2 ∧
    chordTriangle w c d a = 2 ∧ chordTriangle w d a b = 2 := by
  have h₀ := cap a b c
  have h₁ := cap b c d
  have h₂ := cap c d a
  have h₃ := cap d a b
  have ac := skew a c
  have bd := skew b d
  unfold chordQuad at eq
  unfold chordTriangle at h₀ h₁ h₂ h₃ ⊢
  omega

/-- A quadrangle attaining the upper bound uses four distinct labels. -/
theorem chord_quad_distinct (skew : ∀ i j, w i j = -w j i)
    (cap : ∀ i j k, chordTriangle w i j k ≤ 2)
    (eq : chordQuad w a b c d = 4) :
    a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
  obtain ⟨u,v,z,_⟩ := chord_quad_faces skew cap eq
  have sep {i j k : Fin 16} (h : chordTriangle w i j k = 2) :
      i ≠ j ∧ j ≠ k ∧ i ≠ k := by
    have neg : ¬(i = j ∨ j = k ∨ i = k) := by
      intro rep
      rw [repeated_triangle skew rep] at h
      contradiction
    exact ⟨fun e => neg (.inl e), fun e => neg (.inr (.inl e)), fun e => neg (.inr (.inr e))⟩
  exact ⟨(sep u).1, (sep u).2.2, (sep z).2.1.symm, (sep u).2.1, (sep v).2.2, (sep v).2.1⟩

/-- A high triangle or quadrangle under the triangle bound supplies a
simple quadrangle of weight four. All quadrangles have weight at most four. -/
theorem chord_reduction (w : Fin 16 → Fin 16 → ℤ)
    (skew : ∀ i j, w i j = -w j i)
    (cap : ∀ i j k, chordTriangle w i j k ≤ 2)
    (high : (∃ i j k, 3 ≤ chordTriangle w i j k) ∨ (∃ i j k l, 4 ≤ chordQuad w i j k l)) :
    (∃ i j k l, chordQuad w i j k l = 4 ∧
      i ≠ j ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l) ∧
    (∀ i j k l, chordQuad w i j k l ≤ 4) := by
  have upper := chord_quad_bound skew cap
  refine ⟨?_, upper⟩
  rcases high with ⟨i,j,k,h⟩|⟨i,j,k,l,h⟩
  · have := cap i j k
    omega
  · have eq := le_antisymm (upper i j k l) h
    exact ⟨i,j,k,l,eq,chord_quad_distinct skew cap eq⟩

/-- Any rational potential which caps the four forward edges at one,
or makes them equal, gives unit forward edges and two zero chords. -/
theorem chord_normalized (skew : ∀ i j, w i j = -w j i)
    (cap : ∀ i j k, chordTriangle w i j k ≤ 2)
    (eq : chordQuad w a b c d = 4) (p : Fin 16 → ℚ)
    (norm : (chordGauge w p a b ≤ 1 ∧ chordGauge w p b c ≤ 1 ∧
      chordGauge w p c d ≤ 1 ∧ chordGauge w p d a ≤ 1) ∨
      (chordGauge w p a b = chordGauge w p b c ∧
       chordGauge w p b c = chordGauge w p c d ∧
       chordGauge w p c d = chordGauge w p d a)) :
    chordGauge w p a b = 1 ∧ chordGauge w p b c = 1 ∧
    chordGauge w p c d = 1 ∧ chordGauge w p d a = 1 ∧
    chordGauge w p a c = 0 ∧ chordGauge w p c a = 0 ∧
    chordGauge w p b d = 0 ∧ chordGauge w p d b = 0 := by
  obtain ⟨u,v,z,t⟩ := chord_quad_faces skew cap eq
  unfold chordTriangle at u v z t
  unfold chordQuad at eq
  have eq' : (w a b : ℚ) + w b c + w c d + w d a = 4 := by exact_mod_cast eq
  have u' : (w a b : ℚ) + w b c + w c a = 2 := by exact_mod_cast u
  have v' : (w b c : ℚ) + w c d + w d b = 2 := by exact_mod_cast v
  have z' : (w c d : ℚ) + w d a + w a c = 2 := by exact_mod_cast z
  have t' : (w d a : ℚ) + w a b + w b d = 2 := by exact_mod_cast t
  have edges : chordGauge w p a b = 1 ∧ chordGauge w p b c = 1 ∧
      chordGauge w p c d = 1 ∧ chordGauge w p d a = 1 := by
    unfold chordGauge at norm ⊢
    rcases norm with ⟨i,j,k,l⟩|⟨i,j,k⟩ <;> refine ⟨?_,?_,?_,?_⟩ <;> linarith
  obtain ⟨i,j,k,l⟩ := edges
  refine ⟨i,j,k,l,?_,?_,?_,?_⟩ <;> unfold chordGauge at i j k l ⊢ <;> linarith

/-- The normalization can be imposed on any maximizing quadrangle by
assigning a potential supported on its last three vertices. -/
theorem chord_gauge_exists (skew : ∀ i j, w i j = -w j i)
    (cap : ∀ i j k, chordTriangle w i j k ≤ 2)
    (eq : chordQuad w a b c d = 4) :
    ∃ p : Fin 16 → ℚ, chordGauge w p a b = 1 ∧ chordGauge w p b c = 1 ∧
      chordGauge w p c d = 1 ∧ chordGauge w p d a = 1 ∧
      chordGauge w p a c = 0 ∧ chordGauge w p c a = 0 ∧
      chordGauge w p b d = 0 ∧ chordGauge w p d b = 0 := by
  obtain ⟨ab,ac,ad,bc,bd,cd⟩ := chord_quad_distinct skew cap eq
  let p : Fin 16 → ℚ := fun i =>
    if i = b then 1 - (w a b : ℚ)
    else if i = c then 2 - (w a b : ℚ) - w b c
    else if i = d then (w d a : ℚ) - 1
    else 0
  refine ⟨p, chord_normalized skew cap eq p (.inl ?_)⟩
  unfold chordQuad at eq
  have sum : (w a b : ℚ) + w b c + w c d + w d a = 4 := by exact_mod_cast eq
  have ha : p a = 0 := by simp [p,ab,ac,ad]
  have hb : p b = 1 - (w a b : ℚ) := by simp [p]
  have hc : p c = 2 - (w a b : ℚ) - w b c := by simp [p,bc.symm]
  have hd : p d = (w d a : ℚ) - 1 := by simp [p,bd.symm,cd.symm]
  unfold chordGauge
  rw [ha,hb,hc,hd]
  refine ⟨?_,?_,?_,?_⟩ <;> linarith

end Sic4.Dyadic

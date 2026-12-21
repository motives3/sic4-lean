import Sic4.AnchorBridge
import Sic4.ExampleAnti

/-! A lexicographic parametrization of ordered distinct triples and the
seventy representatives needed for evaluation on the Walsh example.
Only the example's symmetry group occurs in the covering argument. -/
noncomputable section
namespace Sic4.Anchor

theorem Triple.ext {p q : Triple} (a : p.a = q.a) (b : p.b = q.b)
    (c : p.c = q.c) : p = q := by
  cases p
  cases q
  simp_all

def Triple.act (σ : Equiv.Perm Label) (p : Triple) : Triple :=
  ⟨σ p.a, σ p.b, σ p.c, σ.injective.ne p.ab, σ.injective.ne p.ac, σ.injective.ne p.bc⟩

/-- Select the first entry freely, the second omitting the first,
and the third omitting the first two. -/
def sample (s : Samples) : Triple :=
  ⟨s.1, s.1.succAbove s.2.1, s.1.succAbove (s.2.1.succAbove s.2.2),
    Fin.ne_succAbove _ _, Fin.ne_succAbove _ _,
    Fin.succAbove_right_injective.ne (Fin.ne_succAbove _ _)⟩

theorem sample_bijective : Function.Bijective sample := by
  constructor
  · rintro ⟨a,b,c⟩ ⟨d,e,f⟩ h
    have ha : a = d := congrArg Triple.a h
    subst d
    have hb : b = e := Fin.succAbove_right_injective (p := a) (congrArg Triple.b h)
    subst e
    have hc : c = f := Fin.succAbove_right_injective (p := b)
      (Fin.succAbove_right_injective (p := a) (congrArg Triple.c h))
    rw [hc]
  · intro p
    obtain ⟨b,hb⟩ := Fin.exists_succAbove_eq p.ab.symm
    obtain ⟨c,hc⟩ := Fin.exists_succAbove_eq p.ac.symm
    have hcb : c ≠ b := by
      intro he
      exact p.bc (hb.symm.trans (he ▸ hc))
    obtain ⟨d,hd⟩ := Fin.exists_succAbove_eq hcb
    exact ⟨(p.a,b,d), Triple.ext rfl hb ((congrArg p.a.succAbove hd).trans hc)⟩

def sampleEquiv : Samples ≃ Triple := Equiv.ofBijective sample sample_bijective

/-- The nonzero second entries are 1,4,5,6,7. Each is expressed
as a zero-based index among the fifteen available entries. -/
def orbitIndex (i : Fin 5) : Fin 15 := ![0,3,4,5,6] i

def orbitSamples (j : Fin 70) : Samples :=
  let v := (finProdFinEquiv (m := 5) (n := 14)).symm j
  (0, orbitIndex v.1, v.2)

def orbitReps : Reps := sample ∘ orbitSamples

theorem orbitReps_apply (i : Fin 5) (k : Fin 14) :
    orbitReps (finProdFinEquiv (i,k)) = sample (0,orbitIndex i,k) := by
  simp only [orbitReps, Function.comp_apply, orbitSamples, Equiv.symm_apply_apply]

set_option maxHeartbeats 1500000 in
private theorem second_cover : ∀ b : Label, b ≠ 0 →
    ∃ i : Fin 5, ∃ k : Fin 3, (Walsh.cycle ^ k.val) (orbitIndex i).succ = b := by
  decide +kernel

/-- Move the first entry by transitivity, and the second by the
order-three stabilizer. The remaining entry then has fourteen choices. -/
theorem orbit_cover (p : Triple) :
    ∃ (j : Fin 70) (σ : Equiv.Perm Label),
      σ ∈ standard.symmetryGroup ∧ p = (orbitReps j).act σ := by
  obtain ⟨g,hg⟩ := Walsh.reaches Walsh.cycle_mem Walsh.switch_mem p.a
  let σ : Equiv.Perm Label := g.val
  have ha : σ 0 = p.a := hg
  have hb : σ.symm p.b ≠ 0 := by
    intro he
    exact p.ab (ha.symm.trans ((congrArg σ he.symm).trans (σ.apply_symm_apply _)))
  obtain ⟨i,k,hk⟩ := second_cover _ hb
  let τ := σ * Walsh.cycle ^ k.val
  have mem : τ ∈ standard.symmetryGroup := standard.symmetryGroup.mul_mem g.property
    (standard.symmetryGroup.pow_mem Walsh.cycle_mem k.val)
  have ta : τ 0 = p.a := by
    have fixed : ∀ n : Fin 3, (Walsh.cycle ^ n.val) 0 = 0 := by decide +kernel
    exact (congrArg σ (fixed k)).trans ha
  have tb : τ (orbitIndex i).succ = p.b :=
    (congrArg σ hk).trans (σ.apply_symm_apply _)
  have tc : τ.symm p.c ≠ 0 := by
    intro he
    exact p.ac (ta.symm.trans ((congrArg τ he.symm).trans (τ.apply_symm_apply _)))
  obtain ⟨u,hu⟩ := Fin.exists_succAbove_eq tc
  have tu : τ u.succ = p.c := (congrArg τ hu).trans (τ.apply_symm_apply _)
  have ui : u ≠ orbitIndex i := by
    intro he
    exact p.bc (tb.symm.trans (he ▸ tu))
  obtain ⟨v,hv⟩ := Fin.exists_succAbove_eq ui
  refine ⟨finProdFinEquiv (i,v),τ,mem,?_⟩
  rw [orbitReps_apply]
  exact Triple.ext ta.symm tb.symm
    (tu.symm.trans (congrArg (fun x : Fin 15 => τ x.succ) hv.symm))

end Sic4.Anchor

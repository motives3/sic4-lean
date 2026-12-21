import Sic4.LinkRecognize

/-! A linear system on edges detects the standard class. -/
noncomputable section
namespace Sic4.Link
open Finset

/-- Only the off-diagonal entries are used. -/
def equations (S : SIC) (w : Label → Label → ℝ) : Prop :=
  ∀ a b k, a ≠ b → a ≠ k → b ≠ k →
    cut (x S a b k) * (w a b - x S a b k * w b k) = 0

def supported (w : Label → Label → ℝ) : Prop :=
  ∃ a b, a ≠ b ∧ w a b ≠ 0

def singular (S : SIC) : Prop :=
  ∃ w, (∀ a b, w a b = w b a) ∧ supported w ∧ equations S w

variable {S : SIC} {w : Label → Label → ℝ} {a b k : Label}

private theorem rotate (h : equations S w) (ab : a ≠ b) (ak : a ≠ k) (bk : b ≠ k)
    (live : w a b ≠ 0) (nz : cut (x S a b k) ≠ 0) :
    x S a b k = 1 ∧ w b k ≠ 0 ∧ w k a ≠ 0 := by
  have t := h b k a bk ab.symm ak.symm
  have u := h k a b ak.symm bk.symm ab
  rw [← x_cyclic S a b k] at t
  rw [x_cyclic S k a b] at u
  have r := (mul_eq_zero.mp (h a b k ab ak bk)).resolve_left nz
  have s := (mul_eq_zero.mp t).resolve_left nz
  have v := (mul_eq_zero.mp u).resolve_left nz
  have self : (1 - (x S a b k)^3) * w a b = 0 := by
    linear_combination r + x S a b k * s + x S a b k ^ 2 * v
  have fac : (1 - x S a b k) * ((x S a b k)^2 + x S a b k + 1) = 0 := by
    linear_combination (mul_eq_zero.mp self).resolve_right live
  have pos : 0 < (x S a b k)^2 + x S a b k + 1 := by
    nlinarith [sq_nonneg (2 * x S a b k + 1)]
  have one := (sub_eq_zero.mp ((mul_eq_zero.mp fac).resolve_right pos.ne')).symm
  rw [one,one_mul] at r s
  exact ⟨one,(sub_eq_zero.mp r) ▸ live,
    ((sub_eq_zero.mp r).trans (sub_eq_zero.mp s)) ▸ live⟩

theorem equations.allowed (h : equations S w) (ab : a ≠ b) (active : w a b ≠ 0) :
    Link.allowed S a b := by
  intro k hk
  obtain ⟨bk,ak⟩ : k ≠ b ∧ k ≠ a := by simpa [away] using hk
  by_cases z : cut (x S a b k) = 0
  · exact Or.inr ((cut_zero _).mp z)
  · exact Or.inl (rotate h ab ak.symm bk.symm active z).1

/-- A nonzero solution suffices even if the two orientations are treated
as separate variables. No independence or symmetry assumption is needed. -/
theorem equations.standard (h : equations S w) (live : supported w) : S.IsStandard := by
  obtain ⟨a,b,ab,active⟩ := live
  have p := h.allowed ab active
  have ex := card_pos.mp ((show 0 < 2 by decide).trans_eq (p.two ab).symm)
  obtain ⟨k,hk⟩ := ex
  obtain ⟨m,one⟩ := mem_filter.mp hk
  obtain ⟨bk,ak⟩ : k ≠ b ∧ k ≠ a := by simpa [away] using m
  have witness := rotate h ab ak.symm bk.symm active (by rw [one]; exact cut_one)
  exact triangle_standard ab ak.symm bk.symm one p
    (h.allowed bk.symm witness.2.1) (h.allowed ak witness.2.2)

private def indicator (Q : Quartet S) (a b : Label) : ℝ :=
  if a ∉ Q.rest ∧ b ∉ Q.rest then 1 else 0

private theorem from_quartet (Q : Quartet S) : singular S := by
  have mem (i : Fin 4) : Q.b i ∉ Q.rest := by
    rw [Q.mem_rest]
    exact fun h => h i rfl
  have from_mem (a : Label) (ha : a ∉ Q.rest) : ∃ i, Q.b i = a := by
    rw [Q.mem_rest] at ha
    simpa using ha
  have hit {a b k : Label} (ab : a ≠ b) (ak : a ≠ k) (bk : b ≠ k)
      (nz : cut (x S a b k) ≠ 0) (ha : a ∉ Q.rest) (hb : b ∉ Q.rest) :
      k ∉ Q.rest ∧ x S a b k = 1 := by
    obtain ⟨i,rfl⟩ := from_mem a ha
    obtain ⟨j,rfl⟩ := from_mem b hb
    have ij : i ≠ j := fun e => ab (congrArg Q.b e)
    have hk : k ∉ Q.rest := fun hk => nz (external Q i j ij k hk)
    obtain ⟨l,rfl⟩ := from_mem k hk
    exact ⟨hk,internal Q i j l ij (fun e => ak (congrArg Q.b e))
      (fun e => bk (congrArg Q.b e))⟩
  refine ⟨indicator Q, fun a b => by simp [indicator,and_comm],
    ⟨Q.b 0,Q.b 1,Q.inj.ne (by decide),by simp [indicator,mem]⟩,?_⟩
  intro a b k ab ak bk
  by_cases z : cut (x S a b k) = 0
  · rw [z,zero_mul]
  by_cases hb : b ∈ Q.rest
  · simp [indicator,hb]
  by_cases ha : a ∈ Q.rest
  · have hk : k ∈ Q.rest := by
      by_contra no
      exact (hit bk ab.symm ak.symm (by rw [← x_cyclic S a b k]; exact z) hb no).1 ha
    simp [indicator,ha,hk]
  obtain ⟨hk,one⟩ := hit ab ak bk z ha hb
  simp [indicator,ha,hb,hk,one]

theorem singular.transfer {T : SIC} {σ : Equiv.Perm Label} (h : S.EquivalentVia T σ)
    (test : singular T) : singular S := by
  obtain ⟨u,symm,⟨a,b,ab,live⟩,eq⟩ := test
  refine ⟨fun i j => u (σ i) (σ j), fun _ _ => symm _ _,
    ⟨σ.symm a,σ.symm b,σ.symm.injective.ne ab,by simpa using live⟩,?_⟩
  intro i j k ij ik jk
  rw [Link.transfer h]
  exact eq _ _ _ (σ.injective.ne ij) (σ.injective.ne ik) (σ.injective.ne jk)

theorem kernel_iff (S : SIC) : singular S ↔ S.IsStandard := by
  constructor
  · rintro ⟨w,_,live,h⟩
    exact h.standard live
  rintro ⟨σ,e⟩
  obtain ⟨T,eq,b,hb,hg⟩ := Sic4.standard.positive_of_third
    Walsh.cycle Walsh.cycle_mem Walsh.cycle_order
  exact singular.transfer e (singular.transfer eq (from_quartet ⟨b,hb,hg⟩))

end Sic4.Link

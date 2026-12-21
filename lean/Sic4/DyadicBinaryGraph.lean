import Sic4.DyadicBiclique
import Sic4.DyadicReverseValues
import Sic4.DyadicExtendValues

/-! The graph of edges with two unit residues. -/
namespace Sic4.Dyadic
open Finset
variable {R F K : Type} [CommRing R] [IsDomain R] [NeZero (2 : R)] [Field F] [CharP F 2]
  [Field K] [CharZero K]

/-- Both endpoints have residue one. The second value is witnessed
in the list and is distinct from both zero and one. -/
def Binary (φ : R →+* F) (f : R →+* K) (T : Matrix (Fin 16) (Fin 16) K)
    (q : K) (i j : Fin 16) : Prop :=
  i ≠ j ∧ ∃ (y : Fin 16 → R) (u : R),
    (∀ x, f (y x) = edge T q i j x) ∧ BinaryValues φ y u

/-- All edge values have residue one. -/
def FlatEdge (φ : R →+* F) (f : R →+* K) (T : Matrix (Fin 16) (Fin 16) K)
    (q : K) (i j : Fin 16) : Prop :=
  i ≠ j ∧ ∀ x, ∃ d : R, f d = edge T q i j x ∧ φ d = 1

omit [IsDomain R] [NeZero (2:R)] in
theorem binary_symm (φ : R →+* F) (units : ∀ z, φ z ≠ 0 → IsUnit z)
    (f : R →+* K) (T : Matrix (Fin 16) (Fin 16) K) (q : K) (sq : q ^ 2 = 5)
    (diag : ∀ i, T i i = q) (opp : ∀ i j, i ≠ j → T i j * T j i = 1)
    (i j : Fin 16) (b : Binary φ f T q i j) : Binary φ f T q j i := by
  obtain ⟨ij,y,u,hy,bin⟩ := b
  obtain ⟨z,v,hz,bz,_⟩ := binary_reverse φ units f T q sq diag opp i j ij y u hy bin
  exact ⟨ij.symm,z,v,hz,bz⟩

/-- Each component with an edge is complete bipartite on at most eight
vertices. Its two sides are the disjoint neighborhoods of the endpoints
of any one edge. The eight-element set may contain other vertices. -/
theorem binary_component (φ : R →+* F) (ker : ∀ z, φ z = 0 → (2:R) ∣ z)
    (units : ∀ z, φ z ≠ 0 → IsUnit z)
    (f : R →+* K) (inj : Function.Injective f)
    (T : Matrix (Fin 16) (Fin 16) K) (q : K) (sq : q ^ 2 = 5)
    (rank : T.rank ≤ 4) (diag : ∀ i, T i i = q)
    (opp : ∀ i j, i ≠ j → T i j * T j i = 1)
    (i j : Fin 16) (b : Binary φ f T q i j) :
    let B := Binary φ f T q
    (∀ x, ¬ (B i x ∧ B j x)) ∧
    (∀ x y, B i x → (B x y ↔ B j y)) ∧
    (∀ x y, B j x → (B x y ↔ B i y)) ∧
    (∃ s : Finset (Fin 16), s.card = 8 ∧ ∀ x, B i x ∨ B j x → x ∈ s) := by
  let B := Binary φ f T q
  let U := FlatEdge φ f T q
  have sym := binary_symm φ units f T q sq diag opp
  have bb (x y z : Fin 16) (xz : x ≠ z) (p : B x y) (r : B y z) : U z x := by
    obtain ⟨xy,a,u,ha,ba⟩ := p
    obtain ⟨yz,c,v,hc,bc⟩ := r
    exact ⟨xz.symm,(binary_incidence φ ker units f inj T q sq rank diag opp
      x y z xy yz xz a c u v ha hc ba bc).2.2.1⟩
  have ub (x y z : Fin 16) (xz : x ≠ z) (p : U x y) (r : B y z) : B x z := by
    obtain ⟨xy,h⟩ := p
    choose a ha using h
    obtain ⟨yz,c,v,hc,bc⟩ := r
    obtain ⟨w,hw,bw,_⟩ := extend_values φ units f T q sq diag opp
      x y z xy yz xz a c v (fun k => (ha k).1) (fun k => (ha k).2) hc bc
    exact ⟨xz,w,v,hw,bw⟩
  have dis (x y : Fin 16) (u : U x y) (b' : B x y) : False := by
    obtain ⟨_,a,v,ha,_,nv,_,k,hk⟩ := b'
    obtain ⟨d,hd,od⟩ := u.2 k
    exact nv (hk.symm.trans ((congrArg φ (inj ((ha k).trans hd.symm))).trans od))
  obtain ⟨d,h,g⟩ := biclique B U sym (fun x p => p.1 rfl) bb ub dis i j b
  refine ⟨d,h,g,?_⟩
  obtain ⟨ij,y,u,hy,by'⟩ := b
  obtain ⟨s,t,a,c,ds,us,hi,hj,nt,ss,ha,hc⟩ :=
    binary_lifts φ ker units f inj T q sq diag opp i j ij y u hy by'
  have card := (two_edge φ units f inj T q sq rank diag opp i j ij s t ds us hi hj nt
    u by'.2.1 by'.1 a c ha hc).1
  refine ⟨s,card,?_⟩
  intro x hx
  rcases hx with p|p
  · by_cases eq : x = j
    · exact eq ▸ hj
    obtain ⟨xj,z,v,hz,bz⟩ := sym i x p
    have hz' : φ (z x) = 1 := by
      obtain ⟨_,_,_,_,_,_,hx',_,_,ss',_⟩ := binary_lifts φ ker units f inj T q sq diag opp x i xj z v hz bz
      exact (ss' _).mp hx'
    have h' := (binary_incidence φ ker units f inj T q sq rank diag opp
      x i j xj ij eq z y v u hz hy bz by').2.1 x
    rw [hz',one_mul] at h'
    exact (ss _).mpr h'
  · by_cases eq : i = x
    · exact eq ▸ hi
    obtain ⟨jx,z,v,hz,bz⟩ := p
    have hz' : φ (z x) = 1 := by
      obtain ⟨_,_,_,_,_,_,_,hx',_,ss',_⟩ := binary_lifts φ ker units f inj T q sq diag opp j x jx z v hz bz
      exact (ss' _).mp hx'
    have h' := (binary_incidence φ ker units f inj T q sq rank diag opp
      i j x ij jx eq y z u v hy hz by' bz).2.1 x
    rw [hz',mul_one] at h'
    exact (ss _).mpr h'

end Sic4.Dyadic

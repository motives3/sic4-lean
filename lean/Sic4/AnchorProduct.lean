import Sic4.AnchorGraph
import Sic4.AnchorDiagram

/-! Products of normalized edges before summing over labels. -/
noncomputable section
namespace Sic4.Anchor.Graph
open Finset Link
variable {V W : Type}

def mono (S : SIC) (a : Label) (l : V → Label) (E : Arcs V) : ℂ :=
  (E.map (fun e => bond S a (l e.1) (l e.2))).prod

def bundle (i j : V) (m : ℤ) : Arcs V :=
  List.replicate m.natAbs (if 0 ≤ m then (i,j) else (j,i))

variable (S : SIC) (a : Label) (l : V → Label)

theorem mono_append (E F : Arcs V) :
    mono S a l (E ++ F) = mono S a l E * mono S a l F := by
  simp only [mono,List.map_append,List.prod_append]

theorem mono_map (w : W → Label) (f : V → W) (E : Arcs V) :
    mono S a w (E.map (Prod.map f f)) = mono S a (w ∘ f) E := by
  rw [mono,List.map_map]
  rfl

theorem mono_bundle (i j : V) (n : ℤ) :
    mono S a l (bundle i j n) = directed S a (l i) (l j) n := by
  unfold bundle directed
  split <;> simp only [mono,List.map_replicate,List.prod_replicate]

theorem reverse_bond (i j : Label) : star (bond S a i j) = bond S a j i := by
  rw [bond,star_mul,star_mul,star_star,edge_star,bond,mul_assoc]

theorem mono_reverse (E : Arcs V) :
    mono S a l (E.map Prod.swap) = star (mono S a l E) := by
  induction E with
  | nil => simp [mono]
  | cons e E ih =>
    obtain ⟨i,j⟩ := e
    change bond S a (l j) (l i) * mono S a l (E.map Prod.swap) =
      star (bond S a (l i) (l j) * mono S a l E)
    rw [ih,star_mul,reverse_bond,mul_comm]

private def phases (E : List V) : ℂ := (E.map (fun i => gauge S a (l i))).prod

private theorem phases_unit (E : List V) :
    phases S a l E * star (phases S a l E) = 1 := by
  induction E with
  | nil => simp [phases]
  | cons i E ih =>
    change (gauge S a (l i) * phases S a l E) * star (gauge S a (l i) * phases S a l E) = 1
    rw [star_mul, mul_comm (star (phases S a l E)), mul_mul_mul_comm,
        gauge_unit,ih,one_mul]

private theorem factor (E : Arcs V) :
    mono S a l E = (Real.sqrt 5 : ℂ)^E.length * term S l E *
      (phases S a l (E.map Prod.fst) * star (phases S a l (E.map Prod.snd))) := by
  induction E with
  | nil => simp [mono,phases]
  | cons e E ih =>
    obtain ⟨i,j⟩ := e
    change bond S a (l i) (l j) * mono S a l E =
      (Real.sqrt 5 : ℂ)^(E.length+1) * (Flow.g S (l i) (l j) * term S l E) *
      (gauge S a (l i) * phases S a l (E.map Prod.fst) *
      star (gauge S a (l j) * phases S a l (E.map Prod.snd)))
    rw [ih, bond, edge, star_mul, pow_succ]
    ring

theorem cancel_gauge (E : Arcs V) (h : (E.map Prod.fst).Perm (E.map Prod.snd)) :
    mono S a l E = (Real.sqrt 5 : ℂ)^E.length * term S l E := by
  have eq : phases S a l (E.map Prod.fst) = phases S a l (E.map Prod.snd) :=
    (h.map _).prod_eq
  rw [factor,eq,phases_unit,mul_one]

theorem front (p : Triple) (m : ℤ) :
    directed S p.a p.b p.c m = tau S p ^ m := by
  rw [directed]
  split
  · rename_i h
    rw [bond_off S p.ab p.ac, ← zpow_natCast, Int.natCast_natAbs,
      abs_of_nonneg h, tau]
  · rename_i h
    have hi : phase S p.a p.c p.b = (tau S p)⁻¹ := by
      rw [inv_eq_of_mul_eq_one_right (tau_unit S p), tau, phase_reverse]
    rw [bond_off S p.ac p.ab, hi, ← zpow_natCast, Int.natCast_natAbs,
      abs_of_neg (not_le.mp h), inv_zpow, zpow_neg, inv_inv]

theorem back (i : Label) (h : a ≠ i) (m : ℤ) :
    directed S a a i m = 1 := by
  unfold directed
  split
  · rw [bond_from S h,one_pow]
  · rw [bond_to S h,one_pow]

end Sic4.Anchor.Graph

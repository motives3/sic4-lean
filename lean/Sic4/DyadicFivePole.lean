import Sic4.DyadicFiveData
import Sic4.DyadicFiveMinor
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Division of the bordered minors at a pole. -/
namespace Sic4.Dyadic
open Matrix
variable {R F K : Type} [CommRing R] [IsDomain R] [NeZero (2:R)]
  [Field F] [CharP F 2] [Field K] [CharZero K]

private def mix {L : Type} [CommRing L] (a b c d u v x y : L) : L :=
  u * (c*y-d*x) + v * (b*x-a*y)

private theorem det_mix {L : Type} [CommRing L] (a b c d u v x y z : L) :
    (!![a,b,u; c,d,v; x,y,z]).det = (a*d-b*c)*z + mix a b c d u v x y := by
  rw [Matrix.det_fin_three]
  change a*d*z - a*v*y - b*c*z + b*v*x + u*c*y - u*d*x = _
  unfold mix
  ring

omit [IsDomain R] [NeZero (2:R)] [CharP F 2] [CharZero K] in
/-- If an entry lies outside the ring, the scalar multiplying it cannot
be a unit when the product has an integral lift. -/
theorem pole_factor (φ : R →+* F) (units : ∀ z, φ z ≠ 0 → IsUnit z)
    (f : R →+* K) (h : K) (out : ∀ z, f z ≠ h)
    (w d g k : R) (nd : φ d ≠ 0)
    (eq : f w * (f d * h + f g) = f k) : φ w = 0 := by
  by_contra nw
  obtain ⟨e,he⟩ := (units (w*d) (by rw [map_mul]; exact mul_ne_zero nw nd)).exists_left_inv
  have inv : f e * (f w * f d) = 1 := by rw [← map_mul,← map_mul,he,map_one]
  apply out (e * (k-w*g))
  rw [map_mul,map_sub,map_mul,← eq]
  linear_combination h * inv

omit [IsDomain R] [NeZero (2:R)] [CharP F 2] in
theorem pole_twice (φ : R →+* F) (ker : ∀ z, φ z = 0 → (2:R) ∣ z)
    (units : ∀ z, φ z ≠ 0 → IsUnit z)
    (f : R →+* K) (h : K) (out : ∀ z, f z ≠ h)
    (n d g k l : R) (nd : φ d ≠ 0)
    (eq : 8*f n * (4*(f d*h+f g)) = (8*f k)*(8*f l)) :
    (4:R) ∣ n := by
  have e : f n * (f d*h + f g) = f (2*(k*l)) := by
    apply mul_left_cancel₀ (show (32:K) ≠ 0 by norm_num)
    rw [map_mul,map_ofNat,map_mul]
    linear_combination eq
  obtain ⟨w,hw⟩ := ker n (pole_factor φ units f h out n d g _ nd e)
  have e' : f w * (f d*h + f g) = f (k*l) := by
    apply mul_left_cancel₀ (show (2:K) ≠ 0 by norm_num)
    rw [hw,map_mul,map_ofNat,map_mul f 2,map_ofNat] at e
    linear_combination e
  obtain ⟨t,ht⟩ := ker w (pole_factor φ units f h out w d g _ nd e')
  exact ⟨t,by rw [hw,ht]; ring⟩

omit [IsDomain R] [NeZero (2:R)] [CharZero K] in
private theorem pole_corrections {φ : R →+* F} {f : R →+* K}
    (ker : ∀ z, φ z = 0 → (2:R) ∣ z) (D : FiveData φ f)
    (p : Fin 5 → F) (red : ∀ i j, φ (D.G i j) = p i*D.z j+D.z i*p j)
    (r i j : Fin 5) (x y : Fin 16) :
    let G := D.G
    let s := D.s
    let d := G r r * G s s - G r s * G s r
    let m := mix (G r r) (G r s) (G s r) (G s s)
    (2:R) ∣ d * D.col y i + m (D.col y r) (D.col y s) (G i r) (G i s) ∧
    (2:R) ∣ d * D.row x j + m (G r j) (G s j) (D.row x r) (D.row x s) ∧
    (2:R) ∣ m (D.col y r) (D.col y s) (D.row x r) (D.row x s) := by
  have skew (u v) : φ (D.G u v) = p u*D.z v - D.z u*p v := by
    rw [red,CharTwo.sub_eq_add]
  dsimp only
  refine ⟨ker _ ?_,ker _ ?_,ker _ ?_⟩ <;>
    simp only [mix,map_mul,map_add,map_sub,skew,D.rc,D.rr] <;> ring

omit [IsDomain R] [NeZero (2:R)] in
/-- A pole in the exterior array forces a second factor of two in every
three-minor of G bordered on the chosen pair of labels. -/
theorem five_pole {φ : R →+* F} {f : R →+* K}
    (ker : ∀ z, φ z = 0 → (2:R) ∣ z) (units : ∀ z, φ z ≠ 0 → IsUnit z)
    (D : FiveData φ f) (p : Fin 5 → F) (r : Fin 5) (nr : p r ≠ 0) (ps : p D.s = 0)
    (red : ∀ i j, φ (D.G i j) = p i*D.z j+D.z i*p j)
    (x y : Fin 16) (out : ∀ v, f v ≠ D.H x y) (i j : Fin 5) :
    (4:R) ∣ minor₃ D.G r D.s i j := by
  let G := D.G
  let s := D.s
  let d := G r r * G s s - G r s * G s r
  let M := minor₃ (fun a b => D.H a b) (D.l r) (D.l s)
  have dn : φ d ≠ 0 := by
    simp [d,G,s,red,ps,D.zs,nr]
  obtain ⟨⟨k,hk⟩,⟨l,hl⟩,⟨g,hg⟩⟩ := pole_corrections ker D p red r i j x y
  have ij : M (D.l i) (D.l j) = 8 * f (minor₃ G r s i j) := by
    unfold M minor₃
    rw [det_mix,det_mix]
    simp only [D.blk,mix,G,map_mul,map_sub,map_add,map_ofNat]
    ring
  have iy : M (D.l i) y = 8 * f k := by
    unfold M minor₃
    rw [det_mix]
    have ek := congrArg f hk
    simp only [D.blk,D.fc,mix,map_mul,map_sub,map_add,map_ofNat,s] at ek ⊢
    linear_combination 4 * ek
  have xj : M x (D.l j) = 8 * f l := by
    unfold M minor₃
    rw [det_mix]
    have el := congrArg f hl
    simp only [D.blk,D.fr,mix,map_mul,map_sub,map_add,map_ofNat,s] at el ⊢
    linear_combination 4 * el
  have xy : M x y = 4 * (f d * D.H x y + f g) := by
    unfold M minor₃
    rw [det_mix]
    have eg := congrArg f hg
    simp only [D.blk,D.fr,D.fc,mix,map_mul,map_sub,map_add,map_ofNat,d,G,s] at eg ⊢
    linear_combination 2 * eg
  apply pole_twice φ ker units f (D.H x y) out _ d g k l dn
  rw [← ij, ← xy, ← iy, ← xj]
  exact pole_minor D.H D.rank (D.l r) (D.l s) (D.l i) x (D.l j) y

omit [IsDomain R] [NeZero (2:R)] in
/-- Divide every three-minor on this pivot by four. The resulting array
has rank at most one. Two further formulas give its entries on the
selected rows and columns. -/
theorem five_residual {φ : R →+* F} {f : R →+* K}
    (ker : ∀ z, φ z = 0 → (2:R) ∣ z) (inj : Function.Injective f)
    (D : FiveData φ f) (p : Fin 5 → F) (r : Fin 5)
    (red : ∀ i j, φ (D.G i j) = p i*D.z j+D.z i*p j)
    (H : Fin 16 → Fin 16 → R) (lift : ∀ x y, f (H x y) = D.H x y) :
    let G := D.G
    let s := D.s
    let d := G r r * G s s - G r s * G s r
    let m := fun u v x y => u*(G s r*y-G s s*x) + v*(G r s*x-G r r*y)
    ∃ W : Fin 16 → Fin 16 → R,
      (∀ x y, 2 * W x y = 2*d*H x y + m (D.col y r) (D.col y s) (D.row x r) (D.row x s)) ∧
      (∀ i x j y, W i j * W x y = W i y * W x j) ∧
      (∀ i j, W (D.l i) (D.l j) = 2 * minor₃ G r s i j) ∧
      (∀ i y, W (D.l i) y = d * D.col y i + m (D.col y r) (D.col y s) (G i r) (G i s)) ∧
      (∀ x j, W x (D.l j) = d * D.row x j + m (G r j) (G s j) (D.row x r) (D.row x s)) ∧
      (∀ i y, (2:R) ∣ W (D.l i) y) ∧ (∀ x j, (2:R) ∣ W x (D.l j)) := by
  intro G s d m
  let M := minor₃ (fun a b => D.H a b) (D.l r) (D.l s)
  choose g hg using fun x y => (pole_corrections ker D p red r r r x y).2.2
  let W (x y) := d * H x y + g x y
  have mw (x y) : M x y = 4 * f (W x y) := by
    unfold M minor₃
    rw [det_mix]
    have eg := congrArg f (hg x y)
    simp only [W,D.blk,D.fr,D.fc,mix,map_mul,map_sub,map_add,map_ofNat,d,G,s,lift] at eg ⊢
    linear_combination 2 * eg
  have wl (i y) : W (D.l i) y = d * D.col y i + m (D.col y r) (D.col y s) (G i r) (G i s) := by
    apply inj
    apply mul_left_cancel₀ (show (4:K) ≠ 0 by norm_num)
    rw [← mw]
    unfold M minor₃
    rw [det_mix]
    simp only [D.blk,D.fc,m,d,G,s,map_mul,map_sub,map_add,map_ofNat,mix]
    ring
  have wr (x j) : W x (D.l j) = d * D.row x j + m (G r j) (G s j) (D.row x r) (D.row x s) := by
    apply inj
    apply mul_left_cancel₀ (show (4:K) ≠ 0 by norm_num)
    rw [← mw]
    unfold M minor₃
    rw [det_mix]
    simp only [D.blk,D.fr,m,d,G,s,map_mul,map_sub,map_add,map_ofNat,mix]
    ring
  refine ⟨W,?_,?_,?_,wl,wr,?_,?_⟩
  · intro x y
    change 2 * (d * H x y + g x y) = 2*d*H x y +
      mix (G r r) (G r s) (G s r) (G s s) (D.col y r) (D.col y s) (D.row x r) (D.row x s)
    linear_combination -(hg x y)
  · intro i x j y
    apply inj
    apply mul_left_cancel₀ (show (4:K)*4 ≠ 0 by norm_num)
    rw [map_mul,map_mul,mul_mul_mul_comm,mul_mul_mul_comm (4:K) 4 (f (W i y)),
      ← mw, ← mw, ← mw, ← mw]
    exact pole_minor D.H D.rank (D.l r) (D.l s) i x j y
  · intro i j
    apply inj
    apply mul_left_cancel₀ (show (4:K) ≠ 0 by norm_num)
    rw [← mw]
    unfold M minor₃
    rw [det_mix,det_mix]
    simp only [D.blk,mix,G,map_mul,map_sub,map_add,map_ofNat]
    ring
  · intro i y
    rw [wl]
    exact (pole_corrections ker D p red r i r y y).1
  · intro x j
    rw [wr]
    exact (pole_corrections ker D p red r r j x x).2.1

end Sic4.Dyadic

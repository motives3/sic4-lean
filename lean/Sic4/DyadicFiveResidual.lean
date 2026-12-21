import Sic4.DyadicFiveSecond
import Sic4.DyadicFivePole

/-! Extending the rectangular contact conditions to further labels. -/
namespace Sic4.Dyadic
open Matrix
variable {R F K : Type} [CommRing R] [IsDomain R] [NeZero (2:R)]
  [Field F] [CharP F 2] [Field K]

theorem residual_zero {φ : R →+* F} {f : R →+* K}
    (ker : ∀ z, φ z = 0 → (2:R) ∣ z) (D : FiveData φ f)
    (p : Fin 5 → F) (r : Fin 5) (nr : p r ≠ 0) (ps : p D.s = 0)
    (red : ∀ i j, φ (D.G i j) = p i*D.z j+D.z i*p j)
    (H W : Fin 16 → Fin 16 → R) (k : Fin 16)
    (ak : D.α k=0) (bk : D.β k=0) (hk : φ (H k k) = 0)
    (sym : ∀ i, ∃ t, D.row k i - D.col k i = 4*t) :
    let G := D.G
    let s := D.s
    let d := G r r * G s s - G r s * G s r
    let m := fun u v x y => u*(G s r*y-G s s*x) + v*(G r s*x-G r r*y)
    (∀ x y, 2 * W x y = 2*d*H x y + m (D.col y r) (D.col y s) (D.row x r) (D.row x s)) →
    (∀ i x j y, W i j * W x y = W i y * W x j) →
    (∀ i j, W (D.l i) (D.l j) = 2 * minor₃ G r s i j) →
    (∀ i y, W (D.l i) y = d * D.col y i + m (D.col y r) (D.col y s) (G i r) (G i s)) →
    (∀ x j, W x (D.l j) = d * D.row x j + m (G r j) (G s j) (D.row x r) (D.row x s)) →
    (∀ i y, (2:R) ∣ W (D.l i) y) → (∀ x j, (2:R) ∣ W x (D.l j)) →
    ∀ x, φ (W k x)=0 ∧ φ (W x k)=0 := by
  intro G s d m form rank block wl wr left right
  have two : φ 2 = 0 := by simp [map_ofNat,CharTwo.two_eq_zero]
  have twoR := NeZero.ne (2:R)
  have gs (i j) : φ (G i j) = φ (G j i) := by
    change φ (D.G i j) = φ (D.G j i)
    rw [red,red]
    ring
  have gd (i) : φ (G i i) = 0 := by rw [show G i i = 2 from D.diag i,two]
  choose c hc using fun i => ker _ (show φ (D.col k i) = 0 by rw [D.rc,ak,zero_mul])
  choose a ha using fun i => ker _ (show φ (D.row k i) = 0 by rw [D.rr,bk,zero_mul])
  have same (i) : φ (a i) = φ (c i) := by
    obtain ⟨t,ht⟩ := sym i
    have e : a i - c i = 2*t := by
      apply mul_left_cancel₀ twoR
      rw [ha,hc] at ht
      linear_combination ht
    simpa [map_sub,map_mul,two,sub_eq_zero] using congrArg φ e
  have kk : φ (W k k) = 0 := by
    have eq : W k k = d*H k k + 2*m (c r) (c s) (a r) (a s) := by
      apply mul_left_cancel₀ twoR
      have e := form k k
      rw [hc,hc,ha,ha] at e
      dsimp only [m] at e ⊢
      linear_combination e
    rw [eq,map_add,map_mul,hk,mul_zero,map_mul,two,zero_mul,add_zero]
  have even (i : Fin 5) : φ (minor₃ G r s i i) = 0 := by
    rw [minor₃,Matrix.det_fin_three]
    change φ (G r r * G s s * G i i - G r r * G s i * G i s -
      G r s * G s r * G i i + G r s * G s i * G i r +
      G r i * G s r * G i s - G r i * G s s * G i r) = 0
    simp only [map_add,map_sub,map_mul,gd,zero_mul,mul_zero,sub_zero,zero_add,gs i r,gs i s,gs s r]
    linear_combination CharTwo.add_self_eq_zero (φ (G r s)*φ (G s i)*φ (G r i))
  have small (i : Fin 5) : (4:R) ∣ W (D.l i) k ∧ (4:R) ∣ W k (D.l i) := by
    let l := d*c i + m (c r) (c s) (G i r) (G i s)
    let b := d*a i + m (G r i) (G s i) (a r) (a s)
    have el : W (D.l i) k = 2*l := by
      rw [wl,hc,hc,hc]
      dsimp only [l,m]
      ring
    have eb : W k (D.l i) = 2*b := by
      rw [wr,ha,ha,ha]
      dsimp only [b,m]
      ring
    have sb : φ l = φ b := by
      simp only [l,b,m,map_mul,map_add,map_sub,same,gd,gs i r,gs i s,gs s r]
      ring
    obtain ⟨t,ht⟩ := ker _ (even i)
    have eq : l*b = t*W k k := by
      apply mul_left_cancel₀ (mul_ne_zero twoR twoR)
      have e := rank (D.l i) k k (D.l i)
      rw [el,eb,block,ht] at e
      linear_combination e
    have lb : φ l = 0 := by
      apply sq_eq_zero_iff.mp
      rw [pow_two, show φ l * φ l = φ l * φ b by rw [sb], ← map_mul,eq,map_mul,kk,mul_zero]
    obtain ⟨a',ea⟩ := ker _ lb
    obtain ⟨b',eb'⟩ := ker _ (sb.symm.trans lb)
    exact ⟨⟨a',by rw [el,ea]; ring⟩,⟨b',by rw [eb,eb']; ring⟩⟩
  have exists_bad : ∃ i j, ¬ (4:R) ∣ minor₃ G r s i j := by
    by_contra! h
    exact five_second φ ker G D.diag D.opp p D.z D.bin red r s nr D.zs ps h
  obtain ⟨i,j,n⟩ := exists_bad
  have reduced : φ (minor₃ G r s i j) = 0 := by
    have alt (x y) : φ (G x y) = p x*D.z y-D.z x*p y := by
      rw [CharTwo.sub_eq_add]
      exact red x y
    rw [minor₃,Matrix.det_fin_three]
    change φ (G r r * G s s * G i j - G r r * G s j * G i s -
      G r s * G s r * G i j + G r s * G s j * G i r +
      G r j * G s r * G i s - G r j * G s s * G i r) = 0
    simp only [map_mul,map_add,map_sub,alt]
    ring
  obtain ⟨t,ht⟩ := ker _ reduced
  have nt : φ t ≠ 0 := by
    intro h
    obtain ⟨v,hv⟩ := ker t h
    exact n ⟨v,by rw [ht,hv]; ring⟩
  intro x
  obtain ⟨a',ea⟩ := (small i).1
  obtain ⟨b',eb⟩ := (small j).2
  obtain ⟨c',ec⟩ := left i x
  obtain ⟨d',ed⟩ := right x j
  have vanish (y v : R) (e : t*y = 2*v) : φ y = 0 := by
    apply (mul_eq_zero.mp _).resolve_left nt
    rw [← map_mul,e,map_mul,two,zero_mul]
  constructor
  · apply vanish _ (c'*b')
    apply mul_left_cancel₀ (mul_ne_zero twoR twoR)
    have h := rank (D.l i) k (D.l j) x
    rw [block,ht,ec,eb] at h
    linear_combination h
  · apply vanish _ (a'*d')
    apply mul_left_cancel₀ (mul_ne_zero twoR twoR)
    have h := rank (D.l i) x (D.l j) k
    rw [block,ht,ea,ed] at h
    linear_combination h

end Sic4.Dyadic

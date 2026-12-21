import Sic4.AnchorChart
import Sic4.AnchorLift
import Sic4.AnchorOriginalBlocks

/-! Exact evaluation at the seventy representatives without expanding
an algebraic expression at every assignment. -/
namespace Sic4.Anchor.Wide
open Link.WalshCheck Weight Graph Finset
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192

def dirs (i j : Label) (m : ℤ) : ℕ :=
  (if 0 ≤ m then code i j else code j i) ^ m.natAbs % modulus

def spokes (s : Spoke) (b c k : Label) : ℕ :=
  dirs 0 k s.x * dirs b k s.y * dirs c k s.z % modulus

def inner (b c : Label) : Filling → ℕ
  | .empty => 1
  | .single u => Finite.total (spokes u b c)
  | .pair u v n => Finite.total fun i => spokes u b c i *
      Finite.total (fun j => spokes v b c j * (code i j ^ n % modulus))

def span (s : Spoke) : ℕ := s.x.natAbs + s.y.natAbs + s.z.natAbs

def cost : Filling → ℕ
  | .empty => 0
  | .single u => span u
  | .pair u v d => span u + span v + d

def degree (d : Diagram) : ℕ := cost d.fill + d.power.natAbs

def scaled (d : Diagram) (p : Triple) : ℕ :=
  (inner p.b p.c d.fill * dirs p.b p.c d.power * 4^(11 - degree d)) % modulus

theorem cost_body (u : Filling) : cost u = (body u).length := by
  cases u <;> simp only [cost,body,span,starArcs,bundle,List.length_append,
    List.length_replicate,List.length_nil]

theorem Code.join {x y : ℂ} {a b k l : ℕ}
    (h : Code ((4:ℂ)^k*x) a (128^k)) (g : Code ((4:ℂ)^l*y) b (128^l)) :
    Code (4^(k+l)*(x*y)) (a*b) (128^(k+l)) := by
  rw [pow_add,pow_add,mul_mul_mul_comm]
  exact h.mul g

theorem dirs_good (i j : Label) (m : ℤ) :
    Code (4^m.natAbs * directed standard 0 i j m) (dirs i j m) (128^m.natAbs) := by
  rw [directed,dirs]
  split <;> rw [← mul_pow] <;> exact ((dephased _ _).pow _).cut

theorem spokes_good (p : Triple) (hp : p.a = 0) (s : Spoke) (i : Label) :
    Code (4^span s * s.val standard p i) (spokes s p.b p.c i) (128^span s) := by
  rw [Spoke.val, hp,spokes,span]
  exact (((dirs_good _ _ _).join (dirs_good _ _ _)).join (dirs_good _ _ _)).cut

theorem inner_good (p : Triple) (hp : p.a = 0) (u : Filling) :
    Code (4^cost u * u.val standard p) (inner p.b p.c u) (256 * 128^cost u) := by
  cases u with
  | empty =>
    rw [cost,inner,Filling.val,pow_zero,pow_zero,mul_one]
    exact Code.one.weaken (by norm_num)
  | single s =>
    rw [inner,Filling.val,mul_sum,cost]
    exact (Code.sum (spokes_good p hp s)).weaken
      (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
  | pair s t n =>
    rw [inner,Filling.val,cost,mul_sum,show (span s + span t + n) = span s + (span t + n)
      by omega,pow_add]
    refine (Code.sum (r := 16 * 128 ^ (span s + (span t + n))) ?_).weaken ?_
    · intro i
      rw [mul_sum]
      have r : 16 * (128:ℤ) ^ (span s + (span t + n)) =
          128^span s * (16 * 128^(span t + n)) := by rw [pow_add,mul_left_comm]
      rw [r]
      have tpart : Code
          (∑ j, 4^(span t+n) * (t.val standard p j * bond standard p.a i j ^ n))
          (Finite.total fun j => spokes t p.b p.c j * (code i j ^ n % modulus))
          (16 * 128^(span t+n)) := by
        apply Code.sum
        intro j
        refine (spokes_good p hp t j).join ?_
        rw [hp, ← mul_pow]
        exact ((dephased _ _).pow n).cut
      have combo := (spokes_good p hp s i).mul tpart
      rw [mul_sum] at combo
      convert combo using 1
      refine sum_congr rfl fun _ _ => ?_
      ring
    · norm_num [← mul_assoc]

theorem scaled_good (d : Diagram) (p : Triple) (hp : p.a = 0) (hd : degree d ≤ 11) :
    Code (4^11 * d.val standard p) (scaled d p) (2^85) := by
  have hb : Code (4^d.power.natAbs * tau standard p ^ d.power)
      (dirs p.b p.c d.power) (128^d.power.natAbs) := by
    rw [← front, hp]
    exact dirs_good _ _ _
  have g := ((inner_good p hp d.fill).mul hb).mul (Code.four.pow (11-degree d))
  rw [mul_mul_mul_comm (4 ^ cost d.fill : ℂ), ← pow_add, mul_assoc (256:ℤ), ← pow_add, mul_assoc (256:ℤ), ← pow_add, mul_right_comm,
    ← pow_add] at g
  have size : cost d.fill + d.power.natAbs + (11-degree d) = 11 :=
    Nat.add_sub_of_le hd
  rw [size] at g
  exact g.cut

theorem recovered (b : Fin 12) (i : Fin (Data.size b)) (j : BasisLabels)
    (x : C) (h : test x (scaled (Data.block b i) (orbitReps j))) :
    evalC x = 4^11 * basisValues (Data.block b) i j := by
  exact (scaled_good _ _ (Finite.mark j)
    (by rw [degree,cost_body]; exact Data.normalized_size b i)).exact h

end Sic4.Anchor.Wide

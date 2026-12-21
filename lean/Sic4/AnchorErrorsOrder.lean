import Sic4.AnchorErrorsCached
import Mathlib.GroupTheory.Perm.Fin

/-! A computable ordering of the 120 terms of a five-by-five determinant.
Each successive digit specifies the image of zero before deleting it. -/
namespace Sic4.Anchor.Elim

def enumerate : (n : ℕ) → Fin n.factorial ≃ Equiv.Perm (Fin n)
  | 0 => ⟨fun _ => 1, fun _ => (0 : Fin 1), fun z => @Subsingleton.elim (Fin 1) _ _ z, fun _ => Subsingleton.elim _ _⟩
  | n+1 => finProdFinEquiv.symm.trans
      ((Equiv.prodCongr (Equiv.refl (Fin (n+1))) (enumerate n)).trans
        Equiv.Perm.decomposeFin.symm)

def parity : (n : ℕ) → Fin n.factorial → ℤ
  | 0, _ => 1
  | n+1, i =>
    let p : Fin (n+1) × Fin n.factorial := finProdFinEquiv.symm i
    (if p.1 = 0 then 1 else -1) * parity n p.2

theorem parity_eq (n : ℕ) (i : Fin n.factorial) :
    parity n i = (Equiv.Perm.sign (enumerate n i) : ℤ) := by
  induction n with
  | zero => simp [parity,enumerate]
  | succ n ih =>
    rw [parity,enumerate]
    let p : Fin (n+1) × Fin n.factorial := finProdFinEquiv.symm i
    change (if p.1 = 0 then 1 else -1) * parity n p.2 =
      (Equiv.Perm.sign (Equiv.Perm.decomposeFin.symm (p.1,enumerate n p.2)) : ℤ)
    rw [Equiv.Perm.decomposeFin.symm_sign,Units.val_mul,ih]
    split <;> simp

def order5 : Fin 120 ≃ Perm5 := enumerate 5

theorem order5_sign (i : Fin 120) :
    parity 5 i = (Equiv.Perm.sign (order5 i) : ℤ) := parity_eq _ _

open Graph

/-- Each packed arc uses six bits. The source and target are the low and
the high three bits, respectively. All endpoints are reduced modulo n. -/
def arcs (n : ℕ) [NeZero n] (code : ℕ) (len : ℕ) : Arcs (Fin n) :=
  List.ofFn (fun k : Fin len =>
    (Fin.ofNat n ((code >>> (6*k.val)) % 8),
     Fin.ofNat n ((code >>> (6*k.val+3)) % 8)))

def act {V W : Type} (f : V ≃ W) (rev : Bool) (E : Arcs V) : Arcs W :=
  (if rev then E.map Prod.swap else E).map (Prod.map f f)

theorem Tree.act {V W : Type} [Fintype V] [Fintype W] {D : ℕ → Stored}
    {E : Arcs V} {r : Sparse ℕ} (h : Tree D E r) (f : V ≃ W) (rev : Bool)
    {F : Arcs W} (test : (Elim.act f rev E).Perm F) : Tree D F r := by
  refine Tree.reorder (Tree.relabel f ?_) test
  split
  · exact h.reverse
  · exact h

def movement (n : ℕ) (j : ℕ) : Equiv.Perm (Fin n) :=
  enumerate n ⟨j % n.factorial, Nat.mod_lt _ (Nat.factorial_pos _)⟩

end Sic4.Anchor.Elim

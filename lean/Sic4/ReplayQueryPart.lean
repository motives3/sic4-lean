import Sic4.ReplayQueryCheck

/-! Splitting triangular checks into small groups limits peak memory. -/
namespace Sic4.Anchor.Replay.Queries

variable {b : Fin 12}

def band (b width k : ℕ) (hm : b < 12) : Prop :=
  ∀ i : Fin width, if h : k*width+i.val < Data.size ⟨b,hm⟩ then
    rowOK ⟨b,hm⟩ ⟨k*width+i.val,h⟩ else True

instance (b width k hm) : Decidable (band b width k hm) := by
  unfold band
  infer_instance

theorem all_bands (i : Fin (Data.size b)) (m rows : ℕ)
    (pos : 0 < m) (full : Data.size b ≤ rows*m)
    (ok : ∀ k : Fin rows, band b.val m k.val b.isLt) : rowOK b i := by
  have large := (Nat.div_lt_iff_lt_mul pos).mpr (i.isLt.trans_le full)
  have h := ok ⟨i.val/m,large⟩ ⟨i.val%m,Nat.mod_lt _ pos⟩
  have e : i.val/m*m+i.val%m = i.val := by rw [Nat.mul_comm,Nat.div_add_mod]
  simpa only [e, i.isLt, dite_true, Fin.eta] using h

end Sic4.Anchor.Replay.Queries

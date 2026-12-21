import Sic4.AnchorCode

/-! Eighteen distinct dephased edge numerators at the first Walsh mark.
The index of each digit and its integral lift are checked below. -/
namespace Sic4.Anchor.Wide
open Link.WalshCheck Weight
set_option maxHeartbeats 15000000
set_option maxRecDepth 8192

def tag (i j : Label) : Fin 18 :=
  Fin.ofNat 18 ((0x624c11c4452888e0ad0d4302b115c41c4450992d3818880883794640292d0292c20caf20e0201d0d10e2562c2813885484cd8106253120215e3400ed1bca402187810624814d2144e484cc188b14056d209c5196226050b3242d1c082790a3030e85240d28c512b844499815a02d790a3208705240c3a00d00021425093ad46635ad51d6600420421296b1ad4a1093996a004016b58d6b5ad6b5ad6b5ad6b5ac) >>> (5*(16*i.val+j.val)) % 32)

def entryNum (k : Fin 18) : C := ![
  (((-2,2),(0,0)),((0,0),(-6,2))),
  (((-2,2),(0,0)),((0,0),(6,-2))),
  (((-1,1),(-1,1)),((-1,1),(1,-1))),
  (((-1,1),(-1,1)),((1,-1),(-1,1))),
  (((-1,1),(1,-1)),((-1,1),(-1,1))),
  (((-1,1),(1,-1)),((1,-1),(1,-1))),
  (((0,0),(-6,2)),((-2,2),(0,0))),
  (((0,0),(-6,2)),((2,-2),(0,0))),
  (((0,0),(0,0)),((-4,0),(0,0))),
  (((0,0),(0,0)),((4,0),(0,0))),
  (((0,0),(6,-2)),((-2,2),(0,0))),
  (((0,0),(6,-2)),((2,-2),(0,0))),
  (((0,4),(0,0)),((0,0),(0,0))),
  (((4,0),(0,0)),((0,0),(0,0))),
  (((5,-1),(-7,3)),((-5,1),(-7,3))),
  (((5,-1),(-7,3)),((5,-1),(7,-3))),
  (((5,-1),(7,-3)),((-5,1),(7,-3))),
  (((5,-1),(7,-3)),((5,-1),(-7,3)))] k

def codes (k : Fin 18) : ℕ := ![
  0x34b4b4b4b4b4b4b4b4b4b4b4b4b4b4b65a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5f1696969696969696969696969696969bf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f31696969696969696969696969696969a3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c5070f0f0f0f0f0f0f0f0f0f0f0f0f0f10ec3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c8,
  0xe9696969696969696969696969696970b4b4b4b4b4b4b4b4b4b4b4b4b4b4b4caad2d2d2d2d2d2d2d2d2d2d2d2d2d2d4ae1e1e1e1e1e1e1e1e1e1e1e1e1e1e1f6ad2d2d2d2d2d2d2d2d2d2d2d2d2d2d42787878787878787878787878787878d861e1e1e1e1e1e1e1e1e1e1e1e1e1e278878787878787878787878787878787db,
  0x8b4b4b4b4b4b4b4b4b4b4b4b4b4b4b4f9e1e1e1e1e1e1e1e1e1e1e1e1e1e1e2afc3c3c3c3c3c3c3c3c3c3c3c3c3c3c4d25a5a5a5a5a5a5a5a5a5a5a5a5a5a5b0b0f0f0f0f0f0f0f0f0f0f0f0f0f0f0fcbc3c3c3c3c3c3c3c3c3c3c3c3c3c3c74b87878787878787878787878787878cdcb4b4b4b4b4b4b4b4b4b4b4b4b4b4b78,
  0xc787878787878787878787878787878de969696969696969696969696969697d12d2d2d2d2d2d2d2d2d2d2d2d2d2d2edc3c3c3c3c3c3c3c3c3c3c3c3c3c3c3d60b4b4b4b4b4b4b4b4b4b4b4b4b4b4b5e52d2d2d2d2d2d2d2d2d2d2d2d2d2d32665a5a5a5a5a5a5a5a5a5a5a5a5a5a62f878787878787878787878787878787d3,
  0x5e1e1e1e1e1e1e1e1e1e1e1e1e1e1e20e969696969696969696969696969697121e1e1e1e1e1e1e1e1e1e1e1e1e1e1eac3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c9296969696969696969696969696969718f0f0f0f0f0f0f0f0f0f0f0f0f0f0f33a1e1e1e1e1e1e1e1e1e1e1e1e1e1e20f969696969696969696969696969696a7,
  0x6d2d2d2d2d2d2d2d2d2d2d2d2d2d2d309e1e1e1e1e1e1e1e1e1e1e1e1e1e1e2892d2d2d2d2d2d2d2d2d2d2d2d2d2d2e125a5a5a5a5a5a5a5a5a5a5a5a5a5a5afde1e1e1e1e1e1e1e1e1e1e1e1e1e1e28169696969696969696969696969696c212d2d2d2d2d2d2d2d2d2d2d2d2d2d31a61e1e1e1e1e1e1e1e1e1e1e1e1e1e20a,
  0xa969696969696969696969696969696ec000000000000000000000000000001030f0f0f0f0f0f0f0f0f0f0f0f0f0f106c000000000000000000000000000000ea1e1e1e1e1e1e1e1e1e1e1e1e1e1e1f203c3c3c3c3c3c3c3c3c3c3c3c3c3c40b83c3c3c3c3c3c3c3c3c3c3c3c3c3c42f30f0f0f0f0f0f0f0f0f0f0f0f0f0f12b,
  0xf4b4b4b4b4b4b4b4b4b4b4b4b4b4b4bcc0000000000000000000000000000019b878787878787878787878787878789dc000000000000000000000000000001ab0f0f0f0f0f0f0f0f0f0f0f0f0f0f10a21e1e1e1e1e1e1e1e1e1e1e1e1e1e24ba1e1e1e1e1e1e1e1e1e1e1e1e1e1e29bb87878787878787878787878787878e9,
  0x74b4b4b4b4b4b4b4b4b4b4b4b4b4b4b84000000000000000000000000000000a387878787878787878787878787878854000000000000000000000000000000830f0f0f0f0f0f0f0f0f0f0f0f0f0f0faa1e1e1e1e1e1e1e1e1e1e1e1e1e1e20f21e1e1e1e1e1e1e1e1e1e1e1e1e1e22038787878787878787878787878787898,
  0x8b4b4b4b4b4b4b4b4b4b4b4b4b4b4b4fc000000000000000000000000000000dc787878787878787878787878787879ac000000000000000000000000000000dcf0f0f0f0f0f0f0f0f0f0f0f0f0f0f1d5e1e1e1e1e1e1e1e1e1e1e1e1e1e1e58de1e1e1e1e1e1e1e1e1e1e1e1e1e1e7fc78787878787878787878787878787c1,
  0xb4b4b4b4b4b4b4b4b4b4b4b4b4b4b4b3ffffffffffffffffffffffffffffffe478787878787878787878787878787823ffffffffffffffffffffffffffffffb4f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0dde1e1e1e1e1e1e1e1e1e1e1e1e1e1e1c5e1e1e1e1e1e1e1e1e1e1e1e1e1e1e0447878787878787878787878787878770,
  0x5696969696969696969696969696969940000000000000000000000000000007cf0f0f0f0f0f0f0f0f0f0f0f0f0f0f19400000000000000000000000000000075e1e1e1e1e1e1e1e1e1e1e1e1e1e1e25fc3c3c3c3c3c3c3c3c3c3c3c3c3c3c5c7c3c3c3c3c3c3c3c3c3c3c3c3c3c3c70cf0f0f0f0f0f0f0f0f0f0f0f0f0f0f2e,
  0x1e1e1e1e1e1e1e1e1e1e1e1e1e1e1e1f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f11c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c6d2d2d2d2d2d2d2d2d2d2d2d2d2d2d2d3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c4b4b4b4b4b4b4b4b4b4b4b4b4b4b4b4c0d2d2d2d2d2d2d2d2d2d2d2d2d2d2d2e74b4b4b4b4b4b4b4b4b4b4b4b4b4b4b4e,
  0x4,
  0xfc3c3c3c3c3c3c3c3c3c3c3c3c3c3c4434b4b4b4b4b4b4b4b4b4b4b4b4b4b4cccf0f0f0f0f0f0f0f0f0f0f0f0f0f0f2ee1e1e1e1e1e1e1e1e1e1e1e1e1e1e1f630f0f0f0f0f0f0f0f0f0f0f0f0f0f10880000000000000000000000000000068a9696969696969696969696969696a06696969696969696969696969696969bf,
  0xd696969696969696969696969696969dc3c3c3c3c3c3c3c3c3c3c3c3c3c3c3db65a5a5a5a5a5a5a5a5a5a5a5a5a5a5c9b4b4b4b4b4b4b4b4b4b4b4b4b4b4b4d01a5a5a5a5a5a5a5a5a5a5a5a5a5a5a7200000000000000000000000000000060c787878787878787878787878787883a87878787878787878787878787878805,
  0xb878787878787878787878787878787dc3c3c3c3c3c3c3c3c3c3c3c3c3c3c3d1fc3c3c3c3c3c3c3c3c3c3c3c3c3c3c4cb4b4b4b4b4b4b4b4b4b4b4b4b4b4b4c0478787878787878787878787878787965a5a5a5a5a5a5a5a5a5a5a5a5a5a5a9d21e1e1e1e1e1e1e1e1e1e1e1e1e1e2301e1e1e1e1e1e1e1e1e1e1e1e1e1e1e4e,
  0x5696969696969696969696969696969934b4b4b4b4b4b4b4b4b4b4b4b4b4b4bc0b4b4b4b4b4b4b4b4b4b4b4b4b4b4b53e1e1e1e1e1e1e1e1e1e1e1e1e1e1e1e7a969696969696969696969696969697270f0f0f0f0f0f0f0f0f0f0f0f0f0f1109a5a5a5a5a5a5a5a5a5a5a5a5a5a5a87a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5bf] k

def code (i j : Label) : ℕ := codes (tag i j)

def before (i j : Label) : C := mulC (((-1,1),0),0) (entry i j)

theorem exact_edge (i j : Label) : evalC (before i j) = 4 * edge standard i j := by
  have hk : evalC (((-1,1),0),0) = ((-1 + Real.sqrt 5 : ℝ) : ℂ) := by
    apply Complex.ext <;> norm_num [evalC,evalR,evalQ]
  have h : Flow.g standard i j =
      ((Walsh.normalizer^2 : ℝ) : ℂ) * evalC (entry i j) := by
    rw [val_entry]
    exact Walsh.scale_overlap _ _ _
  have hn : -1 + Real.sqrt 5 = 4 * Real.sqrt 5 * Walsh.normalizer^2 := by
    have e := Walsh.normalizer_eq
    rw [Walsh.amplitude_eq] at e
    linear_combination (1 - Real.sqrt 5) * e +
      Walsh.normalizer^2 * Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
  rw [before, valC_mul, hk, hn, edge, h]
  push_cast
  ring

theorem digits : ∀ i j, mulC (intC 16) (entryNum (tag i j)) =
    mulC (mulC (if 0=i then intC 4 else before 0 i) (before i j))
      (if 0=j then intC 4 else before j 0) := by decide +kernel

theorem checked : ∀ k, red (entryNum k) = (codes k : Z) ∧ wC (entryNum k) ≤ 128 := by
  decide +kernel

theorem dephased (i j : Label) : Code (4 * bond standard 0 i j) (code i j) 128 := by
  refine ⟨entryNum (tag i j),?_,(checked _).1,(checked _).2⟩
  have w := congrArg evalC (digits i j)
  have hc : evalC (intC 16) = 16 := by
    apply Complex.ext <;> norm_num [evalC,evalR,evalQ,intC]
  have hf : evalC (intC 4) = 4 := by
    apply Complex.ext <;> norm_num [evalC,evalR,evalQ,intC]
  simp only [valC_mul, hc, apply_ite evalC, hf, exact_edge] at w
  have a : (if 0=i then 4 else 4 * edge standard 0 i) = 4 * gauge standard 0 i := by
    unfold gauge
    split <;> simp
  have b : (if 0=j then 4 else 4 * edge standard j 0) = 4 * star (gauge standard 0 j) := by
    unfold gauge
    split
    · rw [star_one,mul_one]
    · rw [edge_star]
  rw [a,b] at w
  rw [bond]
  linear_combination w / 16

end Sic4.Anchor.Wide

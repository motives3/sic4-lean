import Sic4.MarkedEnergy
import Sic4.ProjectedOrthogonal

/-! Compression of the square projection away from the conjugate linear space. -/

noncomputable section
namespace Sic4
open Matrix
open scoped Matrix

private theorem compression_cross (P C : LabelMat)
    (comm : C*Cᵀ = Cᵀ*C) (left : Cᵀ*P=P) (right : P*Cᵀ=P) :
    let X := C*P*C
    (X*Xᵀ).trace = (P*Pᵀ).trace := by
  intro X
  have a : C*Pᵀ=Pᵀ := by rw [← transpose_transpose C, ← transpose_mul, right]
  have b : Pᵀ*C=Pᵀ := by rw [← transpose_transpose C, ← transpose_mul, left]
  have e : P*C*Cᵀ=P*C := by rw [Matrix.mul_assoc, comm, ← Matrix.mul_assoc, right]
  have f : Pᵀ*Cᵀ*C=Pᵀ*Cᵀ := by rw [Matrix.mul_assoc, ← comm, ← Matrix.mul_assoc, b]
  have k : Xᵀ = Cᵀ*Pᵀ*Cᵀ := by
    simp only [X, transpose_mul, Matrix.mul_assoc]
  rw [k]
  change ((C*P*C)*(Cᵀ*Pᵀ*Cᵀ)).trace = _
  rw [Matrix.mul_assoc C P C, Matrix.mul_assoc C, trace_mul_comm C]
  simp only [← Matrix.mul_assoc]
  rw [e, Matrix.mul_assoc P C Pᵀ, a, Matrix.mul_assoc _ Cᵀ C,
    Matrix.mul_assoc P Pᵀ, ← Matrix.mul_assoc Pᵀ Cᵀ C, f,
    ← Matrix.mul_assoc, trace_mul_cycle, left]

private theorem compression_diag (P L : LabelMat)
    (pi : P*P=P) (li : L*L=L) (pt : P.trace=6) :
    let C := (1:LabelMat)-L
    let X := C*P*C
    (X*X).trace = 6 - 2*(P*L).trace + ((P*L)*(P*L)).trace := by
  intro C X
  have ci : C*C=C := by
    unfold C
    rw [Matrix.sub_mul,one_mul,Matrix.mul_sub,mul_one,li,sub_self,sub_zero]
  have e : (X*X).trace = ((P*C)*(P*C)).trace := by
    unfold X
    rw [Matrix.mul_assoc C P C, Matrix.mul_assoc C, trace_mul_comm C]
    simp only [← Matrix.mul_assoc]
    rw [Matrix.mul_assoc P C C, ci, Matrix.mul_assoc _ C C, ci, Matrix.mul_assoc (P*C)]
  have t : (P*L*P).trace = (P*L).trace := by rw [trace_mul_cycle,pi]
  rw [e]
  unfold C
  rw [Matrix.mul_sub P 1 L,mul_one,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,
    trace_sub,trace_sub,trace_sub,pi,pt,← Matrix.mul_assoc P P L,pi,t]
  ring

private theorem gram_compression (P L : LabelMat)
    (ph : Pᴴ=P) (lh : Lᴴ=L) (pi : P*P=P) (li : L*L=L) :
    let A := (P*L)ᴴ * (P*L)
    A.trace = (P*L).trace ∧ (A*A).trace = ((P*L)*(P*L)).trace := by
  intro A
  have h : A = L*P*L := by
    unfold A
    rw [conjTranspose_mul, ph, lh, ← Matrix.mul_assoc, Matrix.mul_assoc L P P,pi]
  rw [h]
  constructor
  · rw [Matrix.mul_assoc, trace_mul_comm L, Matrix.mul_assoc,li]
  · rw [Matrix.mul_assoc L P L,Matrix.mul_assoc L, trace_mul_comm L]
    simp only [← Matrix.mul_assoc]
    rw [Matrix.mul_assoc P L L,li, Matrix.mul_assoc _ L L,li, Matrix.mul_assoc (P*L)]

theorem compressed_overlap (P L : LabelMat)
    (ph : Pᴴ=P) (lh : Lᴴ=L) (pi : P*P=P) (li : L*L=L) (pt : P.trace=6)
    (orth : P*Lᵀ=0) (pair : Lᵀ*L=0) :
    ∃ X B : LabelMat, Xᴴ=X ∧
      (X*Xᵀ).trace = (P*Pᵀ).trace ∧
      (Bᴴ * B).trace = (P*L).trace ∧
      (X*X).trace = 6 - 2*(P*L).trace + ((Bᴴ * B)*(Bᴴ * B)).trace := by
  let C := (1:LabelMat)-L
  have ch : Cᴴ=C := by unfold C; rw [conjTranspose_sub,conjTranspose_one,lh]
  have th : (Lᵀ)ᴴ=Lᵀ := congrArg Matrix.transpose lh
  have ol : Lᵀ*P=0 := by
    have e := congrArg Matrix.conjTranspose orth
    rwa [conjTranspose_mul,ph,th,conjTranspose_zero] at e
  have op : L*Lᵀ=0 := by
    have e := congrArg Matrix.conjTranspose pair
    rwa [conjTranspose_mul,lh,th,conjTranspose_zero] at e
  have c : C*Cᵀ=Cᵀ*C := by
    unfold C
    simp only [transpose_sub,transpose_one,Matrix.sub_mul,Matrix.mul_sub,one_mul,mul_one,
      op,pair,sub_zero]
    abel
  have l : Cᵀ*P=P := by simp [C,Matrix.sub_mul,ol]
  have r : P*Cᵀ=P := by simp [C,Matrix.mul_sub,orth]
  obtain ⟨eq,eq'⟩ := gram_compression P L ph lh pi li
  refine ⟨C*P*C,P*L,?_,compression_cross P C c l r,eq,?_⟩
  · rw [conjTranspose_mul,conjTranspose_mul,ph,ch,Matrix.mul_assoc]
  · rw [eq']
    exact compression_diag P L pi li pt

end Sic4

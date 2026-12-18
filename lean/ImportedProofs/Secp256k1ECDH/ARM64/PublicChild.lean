import ImportedProofs.Secp256k1ECDH.ARM64.Serial
import ImportedProofs.Secp256k1PointMul.ARM64.Equal

namespace Discv5.Imported.Secp256k1ECDH.ARM64

open Arm64 (State)
open Crypto.ARM64.Linked (Word)
open Secp256k1PointAffine.ARM64 (WrapperEntry)
open Crypto.ARM64.Imported (InstructionObservation)
open Secp256k1PublicKey.ARM64 (MulResources affineEntryView)
open Secp256k1PointMul.ARM64 (view view_reg scopeAt SerialEffect SamePublic)
open Secp256k1PointAffine.ARM64 (WrapperPublic)

set_option maxRecDepth 18000
set_option maxHeartbeats 3000000

theorem mul_public {base : Word} {u v s t m n : State} {left right : List InstructionObservation}
    (stack : u.sp = v.sp) (l : MulCall base u s) (r : MulCall base v t)
    (one : MulResources (mulBase base) s) (two : MulResources (mulBase base) t)
    (h : SerialEffect one.invocation left (view (scopeAt (mulBase base) s) m))
    (k : SerialEffect two.invocation right (view (scopeAt (mulBase base) t) n)) :
    left = right := by
  have hs : one.invocation.cpu = view (scopeAt (mulBase base) s) s := rfl
  have ht : two.invocation.cpu = view (scopeAt (mulBase base) t) t := rfl
  have publicArgs : SamePublic one.invocation two.invocation := by
    constructor <;> rw [hs, ht]
    · exact l.stack.trans (stack.trans r.stack.symm)
    · change (view _ s).readReg64 .x0 = (view _ t).readReg64 .x0
      rw [view_reg, view_reg, l.output, r.output, stack]
    · change (view _ s).readReg64 .x1 = (view _ t).readReg64 .x1
      rw [view_reg, view_reg, l.scalar, r.scalar, stack]
    · change (view _ s).readReg64 .x2 = (view _ t).readReg64 .x2
      rw [view_reg, view_reg, l.source, r.source, stack]
    · rw [view_reg, view_reg, l.link, r.link]
  exact h.public_trace publicArgs k

theorem affine_public {base : Word} {u v s t : State} {left right : List InstructionObservation}
    (stack : u.sp = v.sp) (l : AffineCall base u s) (r : AffineCall base v t)
    (one : WrapperEntry s) (two : WrapperEntry t)
    (h : AffineTrace one left) (k : AffineTrace two right) :
    left = right := by
  have same : WrapperPublic s t := by
    refine ⟨l.pc.trans r.pc.symm, ?_, ?_, ?_, l.link.trans r.link.symm⟩
    · rw [l.stack, r.stack, stack]
    · rw [l.output, r.output, stack]
    · rw [l.source, r.source, stack]
  have paired : WrapperPublic (affineEntryView s) (affineEntryView t) :=
    ⟨same.pc, same.sp, by simpa only [affineEntryView, view_reg] using same.out,
      by simpa only [affineEntryView, view_reg] using same.input,
      by simpa only [affineEntryView, view_reg] using same.link⟩
  obtain ⟨ls, rfl⟩ := h
  obtain ⟨rs, rfl⟩ := k
  exact paired.full_trace _ _ ls rs

end Discv5.Imported.Secp256k1ECDH.ARM64

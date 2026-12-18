import ImportedProofs.Secp256k1ECDH.RISCV64.Serial
import ImportedProofs.Secp256k1PointMul.RISCV64.Callable

namespace Discv5.Imported.Secp256k1ECDH.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Secp256k1PointAffine.RISCV64 (WrapperEntry)
open Crypto.RISCV64 (Access)
open Secp256k1PublicKey.RISCV64 (RawMultiply)
open Secp256k1PointMul.RISCV64 (CallableTrace SamePublic)

set_option maxRecDepth 18000
set_option maxHeartbeats 3000000

theorem mul_public {base : Addr} {u v s t : CPU} {left right : List (List Access)}
    (stack : u.reg 2 = v.reg 2) (l : MulCall base u s) (r : MulCall base v t)
    (one : RawMultiply (mulBase base) s) (two : RawMultiply (mulBase base) t)
    (h : CallableTrace one.invocation left)
    (k : CallableTrace two.invocation right) :
    left = right := by
  have publicArgs : SamePublic one.invocation.cpu two.invocation.cpu := by
    refine ⟨l.stack.trans (stack.trans r.stack.symm), ?_, ?_, ?_, l.link.trans r.link.symm⟩
    · change s.reg 10 = t.reg 10
      rw [l.output, r.output, stack]
    · change s.reg 11 = t.reg 11
      rw [l.scalar, r.scalar, stack]
    · change s.reg 12 = t.reg 12
      rw [l.source, r.source, stack]
  exact h.public k publicArgs

theorem affine_public {base : Addr} {u v s t : CPU} {left right : List (List Access)}
    (stack : u.reg 2 = v.reg 2) (l : AffineCall base u s) (r : AffineCall base v t)
    (one : WrapperEntry s) (two : WrapperEntry t)
    (h : AffineTrace one left) (k : AffineTrace two right) :
    left = right := by
  have same : Secp256k1PointAffine.RISCV64.SamePublic s t := by
    refine ⟨l.pc.trans r.pc.symm, ?_, ?_, ?_, l.link.trans r.link.symm⟩
    · rw [l.stack, r.stack, stack]
    · rw [l.output, r.output, stack]
    · rw [l.source, r.source, stack]
  obtain ⟨ls, ptr, rfl⟩ := h
  obtain ⟨rs, ptr', rfl⟩ := k
  exact ls.public_trace one.scoped two.scoped ptr ptr' (Secp256k1PointAffine.RISCV64.wrapper_public same)

end Discv5.Imported.Secp256k1ECDH.RISCV64

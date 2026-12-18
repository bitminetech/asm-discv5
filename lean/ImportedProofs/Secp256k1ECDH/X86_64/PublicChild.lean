import ImportedProofs.Secp256k1ECDH.X86_64.Serial
import ImportedProofs.Secp256k1PointMul.X86_64.Equal

namespace Discv5.Imported.Secp256k1ECDH.X86_64

open X86
open Crypto.Baseline (Authority)
open Secp256k1PointAffine.X86_64 (WrapperEntry)
open Crypto.X86_64 (Event read64_write64)
open Secp256k1PointAffine.X86_64 (PublicInputs native_trace_public AuthorityWithin)
open Secp256k1PointMul.X86_64 (CallableTrace Invocation SamePublic)

set_option maxRecDepth 18000
set_option maxHeartbeats 3000000

theorem MulCall.link {base : Val} {s t : Cpu} (c : MulCall base s t) :
    t.mem.readSize .q (t.regs.get .rsp) = base + 0xc0#64 := by
  rw [c.memory, c.stack, read64_write64]

theorem AffineCall.link {base : Val} {s t : Cpu} (c : AffineCall base s t) :
    t.mem.readSize .q (t.regs.get .rsp) = base + 0xd2#64 := by
  rw [c.memory, c.stack, read64_write64]

theorem mul_public {base : Val} {u v s t : Cpu} {a b : Authority} {left right : List Event}
    (stack : u.regs.get .rsp = v.regs.get .rsp) (l : MulCall base u s) (r : MulCall base v t)
    (one : { inv : Invocation (mulBase base) // inv.cpu = s ∧ AuthorityWithin inv.authority a }) (two : { inv : Invocation (mulBase base) // inv.cpu = t ∧ AuthorityWithin inv.authority b })
    (h : CallableTrace one.val left)
    (k : CallableTrace two.val right) :
    left = right := by
  have publicArgs : SamePublic one.val two.val := by
    constructor <;> rw [one.property.1, two.property.1]
    · rw [l.stack, r.stack, stack]
    · rw [l.source, r.source, stack]
    · rw [l.scalar, r.scalar, stack]
    · rw [l.output, r.output, stack]
    · rw [l.link, r.link]
  exact h.public publicArgs k

theorem affine_public {base : Val} {u v s t : Cpu} {a b : Authority} {left right : List Event}
    (stack : u.regs.get .rsp = v.regs.get .rsp) (l : AffineCall base u s) (r : AffineCall base v t)
    (one : WrapperEntry s a) (two : WrapperEntry t b)
    (h : AffineTrace one left) (k : AffineTrace two right) :
    left = right := by
  have same : PublicInputs s t := by
    refine ⟨l.pc.trans r.pc.symm, ?_, ?_, ?_, l.link.trans r.link.symm⟩
    · rw [l.stack, r.stack, stack]
    · rw [l.output, r.output, stack]
    · rw [l.source, r.source, stack]
  exact h.trans ((native_trace_public one two same).trans k.symm)

end Discv5.Imported.Secp256k1ECDH.X86_64

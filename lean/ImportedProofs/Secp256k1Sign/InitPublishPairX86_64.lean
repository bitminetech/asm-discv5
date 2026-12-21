import ImportedProofs.Secp256k1Sign.InitCommittedX86_64

namespace Discv5.Init.X86_64

open X86
open Crypto.X86_64 (byteView)
open Crypto.ChaCha20.X86_64 (execute)

set_option maxRecDepth 35000
set_option maxHeartbeats 2100000

variable {s t : Cpu} {f : Frame} {e : Edge} {l : LinkLayout} {a b : Config}

theorem At.public_copy (h : At f s (site e)) (k : At f t (site e))
    (dst : s.regs.get .rdi = t.regs.get .rdi) (src : s.regs.get .rsi = t.regs.get .rsi)
    (len : s.regs.get .rdx = t.regs.get .rdx) :
    Copy.X86_64.PublicEq (invoke l f e s) (invoke l f e t) := by
  exact ⟨rfl,dst,src,len,congrArg (· - 8#64) (h.stack.trans k.stack.symm),
    (pushed l e f s).trans (pushed l e f t).symm⟩

theorem Committing.pair {g j} (h : Committing f s a) (k : Committing f t b)
    (left : Copy.X86_64.Entry g (invoke l f .publish s))
    (right : Copy.X86_64.Entry j (invoke l f .publish t)) :
    ∃ u v tr, Copied 2096 (invoke l f .publish s) u tr ∧
      Copied 2096 (invoke l f .publish t) v tr := by
  apply copy_pair left right (h.sitePC.public_copy k.sitePC (h.dst.trans k.dst.symm)
    (h.src.trans k.src.symm) (h.len.trans k.len.symm))
  · exact congrArg BitVec.toNat h.len
  · exact congrArg BitVec.toNat k.len

theorem At.public_zero (h : At f s (site e)) (k : At f t (site e))
    (dst : s.regs.get .rdi = t.regs.get .rdi)
    (len : s.regs.get .rsi = t.regs.get .rsi) :
    Zero.X86_64.PublicEq (invoke l f e s) (invoke l f e t) := by
  exact ⟨rfl,dst,len,congrArg (· - 8#64) (h.stack.trans k.stack.symm),
    (pushed l e f s).trans (pushed l e f t).symm⟩

theorem Clearing.pair {g j} (h : Clearing f s a) (k : Clearing f t b)
    (left : Zero.X86_64.Entry g (invoke l f .clear s))
    (right : Zero.X86_64.Entry j (invoke l f .clear t)) :
    ∃ u v tr, Zeroed 243296 (invoke l f .clear s) u tr ∧
      Zeroed 243296 (invoke l f .clear t) v tr := by
  apply zero_pair left right (h.sitePC.public_zero k.sitePC (h.dst.trans k.dst.symm)
    (h.len.trans k.len.symm))
  · exact congrArg BitVec.toNat h.len
  · exact congrArg BitVec.toNat k.len

end Discv5.Init.X86_64

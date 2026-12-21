import ImportedProofs.Secp256k1Sign.InitFrameX86_64
import ImportedProofs.Secp256k1Sign.InitCopyX86_64
import ImportedProofs.Secp256k1Sign.InitZeroX86_64

namespace Discv5.Init.X86_64

open Discv5.Baseline (Address)
open X86

set_option maxRecDepth 30000
set_option maxHeartbeats 1900000

variable {l : LinkLayout} {f : Frame} {e : Edge} {s t : Cpu} {n : Nat}

abbrev After (f : Frame) (e : Edge) (t : Cpu) := At f t (site e + 5)

theorem pushed (l : LinkLayout) (e : Edge) (f : Frame) (s : Cpu) :
    let a := invoke l f e s
    a.mem.readSize .q a.regs.rsp = f.back e := by
  change (s.mem.writeSize .q (s.regs.get .rsp - 8#64) (f.back e)).readSize .q
    (s.regs.get .rsp - 8#64) = _
  exact Crypto.X86_64.read64_write64 _ _ _

theorem Zeroed.after {tr : List Zero.X86_64.Observation} {g : Zero.X86_64.Grants}
    (h : At f s (site e)) (entry : Zero.X86_64.Entry g (invoke l f e s))
    (done : Zeroed n (invoke l f e s) t tr) :
    After f e t := by
  obtain ⟨kept,stack,pc⟩ := _root_.X86_64.discv5_zero.equal.abi g _ _ _ entry done.1
  refine ⟨⟨?_,?_,?_,?_,?_,?_⟩,?_⟩
  · exact (congrArg Cpu.ms kept).trans h.live
  · exact (congrArg (fun a => a.flags.df) kept).trans h.direction
  · change t.regs.rsp = s.regs.get .rsp - 8#64 + 8#64 at stack
    rw [h.stack,BitVec.sub_add_cancel] at stack
    exact stack
  · exact (congrArg (fun a => a.regs.rbx) kept).trans h.config
  · exact (congrArg (fun a => a.regs.rbp) kept).trans h.stage
  · exact (congrArg (fun a => a.regs.r12) kept).trans h.output
  · exact pc.trans (pushed l e f s)

theorem Copied.after {tr : List Copy.X86_64.Observation} {g : Copy.X86_64.Grants}
    (h : At f s (site e)) (entry : Copy.X86_64.Entry g (invoke l f e s))
    (done : Copied n (invoke l f e s) t tr) :
    After f e t ∧ t.regs.get .rax = s.regs.get .rdi + s.regs.get .rdx := by
  have ret := (_root_.X86_64.discv5_copy.equal.reference g _ _ _ entry done.1).2
  constructor
  case right =>
    exact ret
  obtain ⟨kept,stack,pc⟩ := _root_.X86_64.discv5_copy.equal.abi g _ _ _ entry done.1
  refine ⟨⟨?_,?_,?_,?_,?_,?_⟩,?_⟩
  · exact (congrArg Cpu.ms kept).trans h.live
  · exact (congrArg (fun a => a.flags.df) kept).trans h.direction
  · change t.regs.rsp = s.regs.get .rsp - 8#64 + 8#64 at stack
    rw [h.stack,BitVec.sub_add_cancel] at stack
    exact stack
  · exact (congrArg (fun a => a.regs.rbx) kept).trans h.config
  · exact (congrArg (fun a => a.regs.rbp) kept).trans h.stage
  · exact (congrArg (fun a => a.regs.r12) kept).trans h.output
  · exact pc.trans (pushed l e f s)

end Discv5.Init.X86_64

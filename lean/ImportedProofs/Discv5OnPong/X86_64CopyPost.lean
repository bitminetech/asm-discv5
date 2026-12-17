import ImportedProofs.Discv5OnPong.X86_64CopyEntry
namespace Discv5.OnPong.X86_64
open RequestDispatch
open SendMessage (Layout Word)
open PacketEncode (SameBytes)
open LookupAdvance (Unchanged)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode.X86_64 (fixedRegs)

open Discv5.NodeAdd.X86_64 (continuation)

open Discv5.NodeAdd.X86_64 (Access)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Cpu}
variable {n j : Nat} {q : Address}

variable {u : Cpu} {g : Copy.X86_64.Grants}

theorem copy_return {ys} (entry : Copy.X86_64.Entry g u)
    (run : Copy.X86_64.Completed u t ys) : Returned u t := by
  have abi := X86_64.discv5_copy.equal.abi g u t ys entry run
  have fx := congrArg fixedRegs abi.1
  exact ⟨abi.2.2,abi.2.1,(congrArg Cpu.ms abi.1).trans entry.live,
    ⟨by have h := congrArg (fun s : Cpu => s.regs.rbx) abi.1; exact h,
      by have h := congrArg (fun s : Cpu => s.regs.rbp) abi.1; exact h,
      by have h := congrArg (fun s : Cpu => s.regs.r12) abi.1; exact h,
      by have h := congrArg (fun s : Cpu => s.regs.r13) abi.1; exact h,
      by have h := congrArg (fun s : Cpu => s.regs.r14) abi.1; exact h,
      by have h := congrArg (fun s : Cpu => s.regs.r15) abi.1; exact h⟩,fx⟩

theorem copy_post {back fromAddr : Word} {off : Nat} {ys}
    (o : Start l i d code initial)
    (call : Handoff l code initial s u (childPC initial.rip .copy) back)
    (arg : CopyArgs (baseAt l d off) fromAddr n u)
    (mv : Move l d off fromAddr n)
    (entry : Copy.X86_64.Entry g u)
    (run : Copy.X86_64.Completed u t ys) :
    Pinned l code initial back t ∧ Edit l d off n (byteView s.mem) (byteView t.mem) ∧
    (∀ j < n, (byteView t.mem).read8 (baseAt l d (off+j)) =
      (byteView s.mem).read8 (fromAddr+BitVec.ofNat 64 j)) := by
  have v := o.before.valid
  have copied := arg.effect (code := code) entry run
  obtain ⟨keep,edit,bytes⟩ := mv.copied v o.envelope call.setup copied
  exact ⟨call.resume (copy_return entry run) keep,edit,bytes⟩

end Discv5.OnPong.X86_64

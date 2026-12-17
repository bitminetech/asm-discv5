import ImportedProofs.Discv5OnNodes.X86_64Load
namespace Discv5.OnNodes.X86_64
open OnPong (Bounds top own borrow reserve outer Setup SaveFrame Below in_word offset_record
  Query shape Decoded hdr records header_in field number width readId counts scratch_size)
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

variable {u : Cpu} {authl : LoadBE.X86_64.Authority}

theorem load_return {ys} (entry : LoadBE.X86_64.Entry authl s 8)
    (run : LoadBE.X86_64.Completed s t ys) : Returned s t := by
  obtain ⟨pc,sp,live,env⟩ := X86_64.discv5_load_be.equal.abi authl s 8 t ys entry run
  have regs := env.registers
  have machine := congrArg fixedRegs env.ambient
  refine ⟨pc,sp,live,?_,machine⟩
  exact ⟨by have eq := congrArg Regs.rbx regs; exact eq,by have eq := congrArg Regs.rbp regs; exact eq,
    by have eq := congrArg Regs.r12 regs; exact eq,by have eq := congrArg Regs.r13 regs; exact eq,
    by have eq := congrArg Regs.r14 regs; exact eq,by have eq := congrArg Regs.r15 regs; exact eq⟩

end Discv5.OnNodes.X86_64

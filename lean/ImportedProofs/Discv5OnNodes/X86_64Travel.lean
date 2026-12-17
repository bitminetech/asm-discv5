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

structure Travel (s t : Cpu) : Prop where
  sp : t.regs.rsp = s.regs.rsp
  work : t.regs.r15 = s.regs.r15
  fixed : fixedRegs t = fixedRegs s
  live : t.ms = s.ms
  mem : t.mem = s.mem

theorem Travel.pins {q u : Address} (step : Travel s t)
    (h : Pinned l code initial q s) (atPC : t.rip = u) :
    Pinned l code initial u t := by
  refine ⟨atPC,step.sp.trans h.sp,step.work.trans h.work,
    step.fixed.trans h.fixed,step.live.trans h.live,?_⟩
  rw [step.mem]
  exact h.frame

theorem Travel.data (step : Travel s t) :
    (byteView t.mem) = (byteView s.mem) := by
  rw [step.mem]

theorem Travel.trans {u : Cpu} (h : Travel s t) (k : Travel t u) : Travel s u :=
  ⟨k.sp.trans h.sp,k.work.trans h.work,k.fixed.trans h.fixed,k.live.trans h.live,
    k.mem.trans h.mem⟩

end Discv5.OnNodes.X86_64

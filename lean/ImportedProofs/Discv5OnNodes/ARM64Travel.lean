import ImportedProofs.Discv5OnNodes.ARM64Load
namespace Discv5.OnNodes.ARM64
open OnPong (Bounds top own borrow reserve outer Setup SaveFrame Below in_word offset_record
  Query shape Decoded hdr records header_in field number width readId counts scratch_size)
open RequestDispatch
open SendMessage (Layout Word)
open PacketEncode (SameBytes)
open LookupAdvance (Unchanged)
open Arm64
open Discv5.Baseline
open PacketEncode.ARM64 (fixedRegs)

open Discv5.Bucket.ARM64 (continuation)

open Discv5.Bucket.ARM64 (pushed stack Access setupTrace savedBytes saved_length)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : State}
variable {n j : Nat} {q : Address}

structure Travel (s t : State) : Prop where
  sp : t.sp = s.sp
  work : t.readReg64 (.gpr 28) = s.readReg64 (.gpr 28)
  fp : t.readReg64 (.gpr 29) = s.readReg64 (.gpr 29)
  fixed : fixedRegs t = fixedRegs s
  live : t.status = s.status
  mem : t.mem = s.mem

theorem Travel.pins {q u : Address} (step : Travel s t)
    (h : Pinned l code initial q s) (atPC : t.pc = u) :
    Pinned l code initial u t := by
  refine ⟨atPC,step.sp.trans h.sp,step.work.trans h.work,
    step.fp.trans h.fp,step.fixed.trans h.fixed,step.live.trans h.live,?_⟩
  rw [step.mem]
  exact h.frame

theorem Travel.data (step : Travel s t) :
    t.mem = s.mem := by
  rw [step.mem]

theorem Travel.trans {u : State} (h : Travel s t) (k : Travel t u) : Travel s u :=
  ⟨k.sp.trans h.sp,k.work.trans h.work,k.fp.trans h.fp,k.fixed.trans h.fixed,k.live.trans h.live,
    k.mem.trans h.mem⟩

end Discv5.OnNodes.ARM64

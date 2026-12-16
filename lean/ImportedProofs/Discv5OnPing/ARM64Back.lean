import ImportedProofs.Discv5OnPing.ARM64First

namespace Discv5.OnPing.ARM64
open SendMessage (Layout Input Word)
open Arm64
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.Bucket.ARM64 (continuation)

open Discv5.Bucket.ARM64 (pushed stack Access setupTrace savedBytes saved_length)

set_option maxRecDepth 28000
set_option maxHeartbeats 2000000

variable {l : Layout} {i : Input} {r : Request} {code : Address → Prop}
variable {initial s t : State}

open Discv5.PacketEncode.ARM64 (fixedRegs)
variable {d : Table}

structure Back (l : Layout) (initial : State) (j : Site) (s : State) : Prop where
  pc : s.pc = sitePC initial.pc j
  sp : s.sp = level l
  work : s.readReg64 (.gpr 28) = l.scratch.base
  fixed : fixedRegs s = fixedRegs initial
  live : s.status = .Running

theorem Start.after_field {xs} (o : Start l i r code initial)
    (data : Table.Incoming initial.mem l d)
    (entry : Discv5.Requirements.MsgField.ARM64.Entry (first initial) d.shape)
    (run : Discv5.Requirements.MsgField.ARM64.Completed (first initial) t xs) :
    Back l initial 10 t ∧ t.mem = (first initial).mem ∧
    t.readReg64 .x0 = d.field l := by
  have abi := links.field.abi (first initial) d.shape t xs entry run
  have val := (o.field_args data).returned links.field entry run
  have keep := abi.2.1
  have eq := keep.ambientEq
  have mm := congrArg State.mem eq
  have vv := congrArg State.vregs eq
  have fp := congrArg State.fpsr eq
  have tp := congrArg State.tpidrEl0 eq
  refine ⟨⟨abi.1,abi.2.2.trans o.sp,?_,?_,?_⟩,mm,val⟩
  · exact (keep.registers 28 (by unfold Discv5.Model.MsgField.ARM64.clobbered; decide)).trans o.work
  · exact Prod.ext vv (Prod.ext fp
      (Prod.ext tp (keep.registers 18 (by unfold Discv5.Model.MsgField.ARM64.clobbered; decide))))
  · exact (congrArg State.status eq).trans o.entry.running

end Discv5.OnPing.ARM64

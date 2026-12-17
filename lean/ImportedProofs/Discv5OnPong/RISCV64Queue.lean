import ImportedProofs.Discv5OnPong.RISCV64LoadReturn
noncomputable section

namespace Discv5.OnPong.RISCV64
open RequestDispatch
open SendMessage (Layout Word)
open PacketEncode (SameBytes)
open LookupAdvance (Unchanged)
open LeanRV64D LeanRV64D.Functions
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.PacketEncode.RISCV64 (ramView view_word)
open Discv5.RISCV64.LinuxRAM
open Discv5.Bucket.RISCV64 (savedGpr advanceData)
open Discv5.LogDistance.RISCV64 (link)
open Discv5.Baseline
open PacketEncode.RISCV64 (fixedRegs)

open Sail.ConcurrencyInterfaceV1
open Discv5.RISCV64.LinkedFetch
open Discv5.NodeAdd.RISCV64 (Kept branchState)
open Discv5.Bucket.RISCV64 (stackPointer)

open Discv5.Bucket.RISCV64 (stack pushState savedGpr Access Frame)
open Discv5.LogDistance.RISCV64 (Site)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Machine} {p : Placement} {base : Address}
variable {n j : Nat} {q : Address}

structure ActionArgs (l : Layout) (u : Machine) : Prop where
  work : u.regs.get? .x10 = some l.scratch.base
  kind : u.regs.get? .x11 = some 4#64
  size : u.regs.get? .x12 = some 80#64

variable {u : Machine}

namespace ActionArgs
variable (h : ActionArgs l u)
include h

theorem field : Action.RISCV64.scratchField u = l.scratch.base+16 := by
  rw [Action.RISCV64.scratchField,Action.RISCV64.argScratch,h.work]
  rfl

theorem bytes : Action.RISCV64.size u = 80 := by
  rw [Action.RISCV64.size,Action.RISCV64.argSize,h.size]
  rfl

theorem buffer (data : Supplied l i d (ramView p u)) : Action.RISCV64.buffer p u = l.actions.base := by
  rw [Action.RISCV64.buffer,Action.RISCV64.readWord,← view_word,h.field]
  exact data.data.ptr

theorem capacity (data : Supplied l i d (ramView p u)) : Action.RISCV64.capacity p u = d.capacity := by
  rw [Action.RISCV64.capacity,Action.RISCV64.readWord,← view_word,h.buffer data,data.data.capacity,
    BitVec.toNat_ofNat,Nat.mod_eq_of_lt data.valid.capacityFits]

theorem count (data : Supplied l i d (ramView p u)) : Action.RISCV64.countField p u = l.actions.base+16 := by
  rw [Action.RISCV64.countField,h.buffer data]
  rfl

theorem used (data : Supplied l i d (ramView p u)) : Action.RISCV64.used p u = d.used := by
  have sub := data.valid.capacity
  have cap := data.valid.capacityFits
  rw [Action.RISCV64.used,Action.RISCV64.readWord,← view_word,h.count data,data.data.used,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega)]

theorem output (data : Supplied l i d (ramView p u)) : Action.RISCV64.output p u = (slot l d).base := by
  rw [Action.RISCV64.output,h.buffer data,h.used data]
  rfl

theorem loan (data : Supplied l i d (ramView p u)) :
    Action.RISCV64.bufferLoan p u = ⟨l.actions.base,l.actions.bytes⟩ := by
  rw [Action.RISCV64.bufferLoan,h.buffer data,h.capacity data,data.valid.queue]

end ActionArgs
end Discv5.OnPong.RISCV64

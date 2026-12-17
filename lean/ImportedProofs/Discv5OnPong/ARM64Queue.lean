import ImportedProofs.Discv5OnPong.ARM64LoadReturn
namespace Discv5.OnPong.ARM64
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

structure ActionArgs (l : Layout) (u : State) : Prop where
  work : u.readReg64 .x0 = l.scratch.base
  kind : u.readReg64 .x1 = 4#64
  size : u.readReg64 .x2 = 80#64

variable {u : State}

namespace ActionArgs
variable (h : ActionArgs l u)
include h

theorem field : Action.ARM64.scratchField u = l.scratch.base+16 := by
  rw [Action.ARM64.scratchField,h.work]
  rfl

theorem bytes : Action.ARM64.size u = 80 := by
  rw [Action.ARM64.size,h.size]
  rfl

theorem buffer (data : Supplied l i d u.mem) : Action.ARM64.buffer u = l.actions.base := by
  rw [Action.ARM64.buffer,h.field]
  exact data.data.ptr

theorem capacity (data : Supplied l i d u.mem) : Action.ARM64.capacity u = d.capacity := by
  rw [Action.ARM64.capacity,h.buffer data,data.data.capacity,
    BitVec.toNat_ofNat,Nat.mod_eq_of_lt data.valid.capacityFits]

theorem count (data : Supplied l i d u.mem) : Action.ARM64.countField u = l.actions.base+16 := by
  rw [Action.ARM64.countField,h.buffer data]
  rfl

theorem used (data : Supplied l i d u.mem) : Action.ARM64.used u = d.used := by
  have sub := data.valid.capacity
  have cap := data.valid.capacityFits
  rw [Action.ARM64.used,h.count data,data.data.used,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega)]

theorem output (data : Supplied l i d u.mem) : Action.ARM64.output u = (slot l d).base := by
  rw [Action.ARM64.output,h.buffer data,h.used data]
  rfl

theorem loan (data : Supplied l i d u.mem) :
    Action.ARM64.loan u = ⟨l.actions.base,l.actions.bytes⟩ := by
  rw [Action.ARM64.loan,h.buffer data,h.capacity data,data.valid.queue]

end ActionArgs
end Discv5.OnPong.ARM64

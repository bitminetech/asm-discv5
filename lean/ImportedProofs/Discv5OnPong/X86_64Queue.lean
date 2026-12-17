import ImportedProofs.Discv5OnPong.X86_64LoadReturn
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

structure ActionArgs (l : Layout) (u : Cpu) : Prop where
  work : u.regs.rdi = l.scratch.base
  kind : u.regs.rsi = 4#64
  size : u.regs.rdx = 80#64

variable {u : Cpu}

namespace ActionArgs
variable (h : ActionArgs l u)
include h

theorem field : Action.X86_64.scratchField u = l.scratch.base+16 := by
  rw [Action.X86_64.scratchField,h.work]
  rfl

theorem bytes : Action.X86_64.size u = 80 := by
  rw [Action.X86_64.size,h.size]
  rfl

theorem buffer (data : Supplied l i d (byteView u.mem)) : Action.X86_64.buffer u = l.actions.base := by
  rw [Action.X86_64.buffer,byteView_read64,h.field]
  exact data.data.ptr

theorem capacity (data : Supplied l i d (byteView u.mem)) : Action.X86_64.capacity u = d.capacity := by
  rw [Action.X86_64.capacity,byteView_read64,h.buffer data,data.data.capacity,
    BitVec.toNat_ofNat,Nat.mod_eq_of_lt data.valid.capacityFits]

theorem count (data : Supplied l i d (byteView u.mem)) : Action.X86_64.countField u = l.actions.base+16 := by
  rw [Action.X86_64.countField,h.buffer data]
  rfl

theorem used (data : Supplied l i d (byteView u.mem)) : Action.X86_64.used u = d.used := by
  have sub := data.valid.capacity
  have cap := data.valid.capacityFits
  rw [Action.X86_64.used,byteView_read64,h.count data,data.data.used,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega)]

theorem output (data : Supplied l i d (byteView u.mem)) : Action.X86_64.output u = (slot l d).base := by
  rw [Action.X86_64.output,h.buffer data,h.used data]
  rfl

theorem loan (data : Supplied l i d (byteView u.mem)) :
    Action.X86_64.loan u = ⟨l.actions.base,l.actions.bytes⟩ := by
  rw [Action.X86_64.loan,h.buffer data,h.capacity data,data.valid.queue]

end ActionArgs
end Discv5.OnPong.X86_64

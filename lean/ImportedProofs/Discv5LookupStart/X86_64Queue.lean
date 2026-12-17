import ImportedProofs.Discv5LookupStart.X86_64AdvancePost
namespace Discv5.LookupStart.X86_64
open RequestDispatch
open Reply (upper)
open NodesSend (level nested)
open CandidateInsert (Candidate)
open RequestDispatch.X86_64
open SendMessage (Layout)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode.X86_64 (fixedRegs)

open Discv5.NodeAdd.X86_64 (continuation)

open Discv5.NodeAdd.X86_64 (Access)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {book : Directory} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Cpu} {auth : MsgFinish.X86_64.Authority}
variable {k : Fin 4} {n : Nat} {q : Address}
open LookupAdvance (StateAt Identified lookupArea lookup_inside LookupEdit)

open LookupAdvance (targetByte)

variable {u : Cpu} {auth : EmitDone.X86_64.Grants}

structure QueueData (l : Layout) (i : Input) (initial u : Cpu) : Prop where
  scratch : u.regs.rdi = l.scratch.base
  field : Action.X86_64.scratchField u = l.scratch.base+16
  target : (EmitDone.X86_64.input u).base = (source initial)
  buffer : Action.X86_64.buffer u = l.actions.base
  capacity : Action.X86_64.capacity u = i.capacity
  count : Action.X86_64.used u = i.used
  ticket : EmitDone.X86_64.found u = 0
  contents : ∀ k < 32, EmitDone.X86_64.targetBytes u k = targetByte i.target k

theorem queue_data (arg : DoneArgs l initial u) (h : ReadyDone l i d code (source initial) (byteView u.mem)) :
    QueueData l i initial u := by
  have work : u.regs.rdi = l.scratch.base := arg.first
  have source : (EmitDone.X86_64.input u).base = (source initial) := arg.second
  have field : Action.X86_64.scratchField u = l.scratch.base+16 := by
    rw [Action.X86_64.scratchField,work]
    rfl
  have ptr : Action.X86_64.buffer u = l.actions.base := by
    rw [Action.X86_64.buffer,byteView_read64,field]
    exact h.core.ptr
  refine ⟨work,field,source,ptr,?_,?_,arg.third,?_⟩
  · rw [Action.X86_64.capacity,byteView_read64,ptr,h.core.capacity,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt h.space.valid.capacityFits,h.cap]
  · have small : d.used < 2^64 := by
      have := h.space.valid.capacityFits
      have := h.space.valid.capacity
      omega
    have word : Action.X86_64.countField u = l.actions.base+16 := by
      rw [Action.X86_64.countField,ptr]
      rfl
    rw [Action.X86_64.used,byteView_read64,word,h.core.used,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt small,h.used]
  · intro k hk
    change (byteView u.mem).read8 ((EmitDone.X86_64.input u).base + BitVec.ofNat 64 k) = _
    rw [source]
    exact h.target k hk

theorem QueueData.areas (facts : QueueData l i initial u) (h : ReadyDone l i d code (source initial) (byteView u.mem)) :
    Action.X86_64.loan u = native l.actions ∧ EmitDone.X86_64.actionBytes u = native (outputArea l i) ∧
      EmitDone.X86_64.usedWord u = native (usedArea l) := by
  have size := h.space.valid.queue.trans h.cap
  constructor
  · rw [Action.X86_64.loan,facts.buffer,facts.capacity,← size]
    rfl
  constructor
  · rw [EmitDone.X86_64.actionBytes,Action.X86_64.output,facts.buffer,facts.count]
    rfl
  · rw [EmitDone.X86_64.usedWord,Action.X86_64.countField,facts.buffer]
    rfl

end Discv5.LookupStart.X86_64

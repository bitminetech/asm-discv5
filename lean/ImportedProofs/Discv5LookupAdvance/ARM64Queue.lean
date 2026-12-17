import ImportedProofs.Discv5LookupAdvance.ARM64DoneFixed
namespace Discv5.LookupAdvance.ARM64
open RequestDispatch
open Reply (upper)
open NodesSend (level nested)
open CandidateInsert (Candidate)
open RequestDispatch.ARM64
open SendMessage (Layout)
open Arm64
open Discv5.Baseline
open PacketEncode.ARM64 (fixedRegs)

open Discv5.Bucket.ARM64 (continuation)

open Discv5.Bucket.ARM64 (pushed stack Access setupTrace savedBytes saved_length)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {peers : Peers} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : State}
variable {j : Fin 16} {cand : Candidate} {progress : Progress}

variable {u : State}

structure QueueData (l : Layout) (i : Input) (u : State) : Prop where
  scratch : u.readReg64 .x0 = l.scratch.base
  field : Action.ARM64.scratchField u = l.scratch.base+16
  target : (EmitDone.ARM64.input u).base = (lookupArea l i.lookup).base
  buffer : Action.ARM64.buffer u = l.actions.base
  capacity : Action.ARM64.capacity u = i.capacity
  count : Action.ARM64.used u = i.used
  ticket : EmitDone.ARM64.found u = i.found
  contents : ∀ k < 32, EmitDone.ARM64.targetBytes u k = targetByte i.target k

theorem queue_data (arg : DoneInput l i u) (h : ReadyDone l i d code u.mem) :
    QueueData l i u := by
  have work : u.readReg64 .x0 = l.scratch.base := arg.first
  have source : (EmitDone.ARM64.input u).base = (lookupArea l i.lookup).base := arg.second
  have field : Action.ARM64.scratchField u = l.scratch.base+16 := by
    rw [Action.ARM64.scratchField,work]
    rfl
  have ptr : Action.ARM64.buffer u = l.actions.base := by
    rw [Action.ARM64.buffer,field]
    exact h.core.ptr
  refine ⟨work,field,source,ptr,?_,?_,arg.third,?_⟩
  · rw [Action.ARM64.capacity,ptr,h.core.capacity,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt h.space.valid.capacityFits,h.cap]
  · have small : d.used < 2^64 := by
      have := h.space.valid.capacityFits
      have := h.space.valid.capacity
      omega
    have word : Action.ARM64.countField u = l.actions.base+16 := by
      rw [Action.ARM64.countField,ptr]
      rfl
    rw [Action.ARM64.used,word,h.core.used,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt small,h.used]
  · intro k hk
    change u.mem.read8 ((EmitDone.ARM64.input u).base + BitVec.ofNat 64 k) = _
    rw [source]
    exact h.target k hk

theorem QueueData.areas (facts : QueueData l i u) (h : ReadyDone l i d code u.mem) :
    Action.ARM64.loan u = native l.actions ∧ EmitDone.ARM64.actionBytes u = native (outputArea l i) ∧
      EmitDone.ARM64.usedWord u = native (usedArea l) := by
  have size := h.space.valid.queue.trans h.cap
  constructor
  · rw [Action.ARM64.loan,facts.buffer,facts.capacity,← size]
    rfl
  constructor
  · rw [EmitDone.ARM64.actionBytes,Action.ARM64.output,facts.buffer,facts.count]
    rfl
  · rw [EmitDone.ARM64.usedWord,Action.ARM64.countField,facts.buffer]
    rfl

end Discv5.LookupAdvance.ARM64

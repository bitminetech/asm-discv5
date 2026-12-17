import ImportedProofs.Discv5LookupStart.RISCV64AdvancePost
noncomputable section

namespace Discv5.LookupStart.RISCV64
open RequestDispatch
open Reply (upper)
open NodesSend (level nested)
open CandidateInsert (Candidate)
open RequestDispatch.RISCV64
open SendMessage (Layout)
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

variable {l : Layout} {i : Input} {book : Directory} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Machine} {p : Placement} {base : Address}
variable {k : Fin 4} {n : Nat} {q : Address}
open LookupAdvance (StateAt Identified lookupArea lookup_inside LookupEdit)

open LookupAdvance (targetByte)

variable {u : Machine}

structure QueueData (p : Placement) (l : Layout) (i : Input) (initial u : Machine) : Prop where
  scratch : Action.RISCV64.argScratch u = l.scratch.base
  field : Action.RISCV64.scratchField u = l.scratch.base+16
  target : (EmitDone.RISCV64.targetRegion u).base = (source initial)
  buffer : Action.RISCV64.buffer p u = l.actions.base
  capacity : Action.RISCV64.capacity p u = i.capacity
  count : Action.RISCV64.used p u = i.used
  ticket : EmitDone.RISCV64.foundValue u = 0
  contents : ∀ k < 32, EmitDone.RISCV64.targetContents p u k = targetByte i.target k

theorem queue_data (arg : DoneArgs l initial u) (h : ReadyDone l i d code (source initial) (ramView p u)) :
    QueueData p l i initial u := by
  have work : Action.RISCV64.argScratch u = l.scratch.base := by rw [Action.RISCV64.argScratch,arg.first]; rfl
  have source : (EmitDone.RISCV64.targetRegion u).base = (source initial) := by
    unfold EmitDone.RISCV64.targetRegion EmitDone.RISCV64.targetPointer
    rw [arg.second]
    rfl
  have field : Action.RISCV64.scratchField u = l.scratch.base+16 := by
    rw [Action.RISCV64.scratchField,work]
    rfl
  have ptr : Action.RISCV64.buffer p u = l.actions.base := by
    rw [Action.RISCV64.buffer,Action.RISCV64.readWord,← view_word,field]
    exact h.core.ptr
  refine ⟨work,field,source,ptr,?_,?_,?_,?_⟩
  · rw [Action.RISCV64.capacity,Action.RISCV64.readWord,← view_word,ptr,h.core.capacity,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt h.space.valid.capacityFits,h.cap]
  · have small : d.used < 2^64 := by
      have := h.space.valid.capacityFits
      have := h.space.valid.capacity
      omega
    have word : Action.RISCV64.countField p u = l.actions.base+16 := by
      rw [Action.RISCV64.countField,ptr]
      rfl
    rw [Action.RISCV64.used,Action.RISCV64.readWord,← view_word,word,h.core.used,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt small,h.used]
  · rw [EmitDone.RISCV64.foundValue,arg.third]; rfl
  · intro k hk
    change (ramView p u).read8 ((EmitDone.RISCV64.targetRegion u).base + BitVec.ofNat 64 k) = _
    rw [source]
    exact h.target k hk

theorem QueueData.areas (facts : QueueData p l i initial u) (h : ReadyDone l i d code (source initial) (ramView p u)) :
    Action.RISCV64.bufferLoan p u = native l.actions ∧ EmitDone.RISCV64.outputRegion p u = native (outputArea l i) ∧
      EmitDone.RISCV64.countRegion p u = native (usedArea l) := by
  have size := h.space.valid.queue.trans h.cap
  constructor
  · rw [Action.RISCV64.bufferLoan,facts.buffer,facts.capacity,← size]
    rfl
  constructor
  · rw [EmitDone.RISCV64.outputRegion,Action.RISCV64.output,facts.buffer,facts.count]
    rfl
  · rw [EmitDone.RISCV64.countRegion,Action.RISCV64.countField,facts.buffer]
    rfl

end Discv5.LookupStart.RISCV64

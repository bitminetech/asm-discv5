import ImportedProofs.Discv5LookupAdvance.ARM64DoneMapping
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

theorem done_entry (o : Start l i peers d code initial)
    (call : Handoff l code s u (childPC initial.pc .emit_done) (sitePC initial.pc 71))
    (facts : QueueData l i u) (ready : ReadyDone l i d code u.mem)
    (map : DoneMapping i.capacity u code) : EmitDone.ARM64.Entry i.capacity u := by
  have safe := emit_separate o call facts ready map
  have queue := (facts.areas ready).1
  have valid := o.space.valid
  have source : (EmitDone.ARM64.input u).Valid := by
    rw [facts.targetArea]
    exact (target_region valid i.lookup).1
  have apart : ∀ q, (Action.ARM64.loan u).Contains q → ¬ EmitDone.ARM64.LocalWrite u q := by
    rw [queue]
    intro q member localWrite
    exact (data_region o.space (.inr (.inr member))).2.2 (call.nested o localWrite)
  have loanOk : (Region.mk (Action.ARM64.buffer u) i.capacity).Valid := by
    rw [facts.buffer,← ready.room.1]
    exact valid.actions.1
  have back (k : Nat) (hk : k < 4) :
      ¬ EmitDone.ARM64.LocalWrite u (continuation u+BitVec.ofNat 64 k) ∧
      ¬ (Action.ARM64.loan u).Contains (continuation u+BitVec.ofNat 64 k) := by
    have ok := text_outside o.space (.inl (map.resume k hk))
    rw [queue]
    exact ⟨fun inStack => ok.1 (call.nested o inStack),ok.2⟩
  exact {
    running := call.live
    callerImage := map.callerImage
    actionImage := map.actionImage
    zeroImage := map.zeroImage
    copyImage := map.copyImage
    codeValid := map.codeValid
    codeBelow := map.codeBelow
    stackLower := (call.done_stack o).2.2
    stackAligned := (call.bounds o).2.2
    stackRead := map.stackRead
    stackWrite := map.stackWrite
    actionStackRead := map.actionStackRead
    actionStackWrite := map.actionStackWrite
    inputValid := source
    inputRead := map.inputRead
    scratchValid := by rw [facts.scratch]; exact (context_room valid).1
    scratchRead := map.scratchRead
    countRead := map.countRead
    capacityRead := map.capacityRead
    scratchAligned := by rw [facts.field]; exact (context_room valid).2
    bufferAligned := by rw [facts.buffer]; exact valid.actions.2
    bufferValid := loanOk
    sizeHeader := facts.capacity
    usedFits := by rw [facts.count]; exact ready.room.2.1
    usedAligned := by rw [facts.count]; exact ready.room.2.2
    bufferWrite := map.bufferWrite
    stacksApart := by
      intro r hr
      have free : ∀ q, r.Contains q → ¬ EmitDone.ARM64.LocalWrite u q := by
        rcases List.mem_cons.mp hr with rfl|hr
        · exact apart
        · exact fun q hit => (safe r hr q hit).1
      exact ⟨fun q hit member => free q hit (.inl member),fun q hit member => free q hit (.inr member)⟩
    bufferApart := fun r hr q hit => (safe r hr q hit).2
    continuationAligned := map.continuationAligned
    continuationExec := map.continuationExec
    continuationOutside := map.continuationOutside
    continuationStable := fun k hk =>
      ⟨fun v => (back k hk).1 (.inl v),fun v => (back k hk).1 (.inr v),(back k hk).2⟩ }

end Discv5.LookupAdvance.ARM64

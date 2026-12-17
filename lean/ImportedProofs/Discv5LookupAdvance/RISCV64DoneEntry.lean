import ImportedProofs.Discv5LookupAdvance.RISCV64DoneMapping
noncomputable section

namespace Discv5.LookupAdvance.RISCV64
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

variable {l : Layout} {i : Input} {peers : Peers} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Machine} {p : Placement} {base : Address}
variable {j : Fin 16} {cand : Candidate} {progress : Progress}

variable {u : Machine}

theorem done_entry (o : Start p base l i peers d code initial)
    (call : Handoff p l code s u (childPC base .emit_done) (sitePC base 76)) (regs : DoneInput l i u)
    (facts : QueueData p l i u) (ready : ReadyDone l i d code (ramView p u))
    (map : DoneMapping p u (childPC base .emit_done) code) : EmitDone.RISCV64.Entry p i.capacity u (childPC base .emit_done) := by
  have safe := emit_separate o call facts ready map
  have queue := (facts.areas ready).1
  have valid := o.space.valid
  have source : (EmitDone.RISCV64.targetRegion u).Valid := by
    rw [facts.targetArea]
    exact (target_region valid i.lookup).1
  have apart : ∀ q, (Action.RISCV64.bufferLoan p u).Contains q → ¬ EmitDone.RISCV64.PrivateStack u q := by
    rw [queue]
    intro q member localWrite
    exact (data_region o.space (.inr (.inr member))).2.2 (call.nested o localWrite)
  have loanOk : (Region.mk (Action.RISCV64.buffer p u) i.capacity).Valid := by
    rw [facts.buffer,← ready.room.1]
    exact valid.actions.1
  have back := text_outside o.space (.inl map.resume)
  have linkReg : u.regs.get? .x1 = some (link u) := by
    obtain ⟨v,hv⟩ := call.live 0 (by decide)
    change u.regs.get? .x1 = some v at hv
    rw [link,hv]
    rfl
  exact {
    platform := map.platform
    pc := call.pc
    alignment := map.alignment
    callerValid := map.callerValid
    callerLoaded := map.callerLoaded
    actionValid := map.actionValid
    actionLoaded := map.actionLoaded
    zeroValid := map.zeroValid
    zeroLoaded := map.zeroLoaded
    copyValid := map.copyValid
    copyLoaded := map.copyLoaded
    codeBelow := map.codeBelow
    stackReg := by rw [(call.bounds o).1]; exact call.sp
    stackAligned := (call.bounds o).2.2
    stackLower := (call.done_stack o).2.2
    stackApart := fun q hit =>
      ⟨fun v => (safe q (.inl v)).1 hit,fun v => (safe q (.inr v)).1 hit,fun v => apart q v hit⟩
    bufferApart := fun q hit =>
      ⟨fun a => (safe q (.inl a)).2 hit,fun a => (safe q (.inr a)).2 hit⟩
    scratchReg := by rw [facts.scratch]; exact regs.first
    targetReg := by rw [EmitDone.RISCV64.targetPointer,regs.second]; rfl
    foundReg := by rw [facts.ticket]; exact regs.third
    contextValid := by rw [facts.scratch]; exact (context_room valid).1
    scratchAligned := by rw [facts.scratch]; exact o.scratchAligned
    targetValid := source
    bufferValid := loanOk
    bufferAligned := by rw [facts.buffer]; exact valid.actions.2
    capacityHeader := facts.capacity
    usedFits := by rw [facts.count]; exact ready.room.2.1
    usedAligned := by rw [facts.count]; exact ready.room.2.2
    linkReg := linkReg
    linkAligned := map.linkAligned
    linkExecutable := map.linkExecutable
    linkApart := by
      refine ⟨map.linkApart,?_⟩
      rintro (hit|hit)
      · exact back.1 (call.nested o hit)
      · rw [queue] at hit
        exact back.2 hit
    saved := call.live }

end Discv5.LookupAdvance.RISCV64

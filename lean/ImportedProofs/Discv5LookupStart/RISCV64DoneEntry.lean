import ImportedProofs.Discv5LookupStart.RISCV64DoneMapping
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

theorem done_entry (o : Start p base l i book d code initial)
    (call : Handoff p l code s u (childPC base .emit_done) (sitePC base 30)) (regs : DoneArgs l initial u)
    (facts : QueueData p l i initial u) (ready : ReadyDone l i d code (source initial) (ramView p u))
    (map : DoneMapping p u (childPC base .emit_done) code) : EmitDone.RISCV64.Entry p i.capacity u (childPC base .emit_done) := by
  have safe := emit_separate o call facts ready map
  have queue := (facts.areas ready).1
  have valid := o.space.valid
  have source : (EmitDone.RISCV64.targetRegion u).Valid := by
    rw [facts.targetArea]
    exact o.input.valid
  have apart : ∀ q, (Action.RISCV64.bufferLoan p u).Contains q → ¬ EmitDone.RISCV64.PrivateStack u q := by
    rw [queue]
    intro q member localWrite
    exact (call.nested o localWrite).separate o.envelope o.space (.inr (.inr (.inr member)))
  have loanOk : (Region.mk (Action.RISCV64.buffer p u) i.capacity).Valid := by
    rw [facts.buffer,← ready.room.1]
    exact valid.actions.1
  have back := text_outside o.envelope o.space (.inl map.resume)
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
    stackReg := by rw [stackPointer,call.sp]; rfl
    stackAligned := (call.bounds o).2.1
    stackLower := by have h := (call.bounds o).1; change (stackPointer u).toNat = l.sp.toNat + 224 at h; omega
    stackApart := fun q hit =>
      ⟨fun v => (safe q (.inl v)).1 hit,fun v => (safe q (.inr v)).1 hit,fun v => apart q v hit⟩
    bufferApart := fun q hit =>
      ⟨fun a => (safe q (.inl a)).2 hit,fun a => (safe q (.inr a)).2 hit⟩
    scratchReg := by rw [facts.scratch]; exact regs.first
    targetReg := by rw [EmitDone.RISCV64.targetPointer,regs.second]; rfl
    foundReg := by rw [facts.ticket]; exact regs.third
    contextValid := by rw [facts.scratch]; exact (LookupAdvance.context_room valid).1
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

end Discv5.LookupStart.RISCV64

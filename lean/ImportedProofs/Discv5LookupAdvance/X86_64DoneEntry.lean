import ImportedProofs.Discv5LookupAdvance.X86_64DoneMapping
namespace Discv5.LookupAdvance.X86_64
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

variable {l : Layout} {i : Input} {peers : Peers} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Cpu} {auth : MsgFinish.X86_64.Authority}
variable {j : Fin 16} {cand : Candidate} {progress : Progress}

variable {u : Cpu} {auth : EmitDone.X86_64.Grants}

theorem done_entry (o : Start l i peers d code initial)
    (parent : Pinned l i code initial (sitePC initial.rip 63) s)
    (call : Handoff l code s u (childPC initial.rip .emit_done) (sitePC initial.rip 67))
    (facts : QueueData l i u) (ready : ReadyDone l i d code (byteView u.mem))
    (map : DoneMapping auth u code) : EmitDone.X86_64.Entry auth i.capacity u := by
  have safe := emit_separate o call facts ready map
  have queue := (facts.areas ready).1
  have valid := o.space.valid
  have source : (EmitDone.X86_64.input u).Valid := by
    rw [facts.targetArea]
    exact (target_region valid i.lookup).1
  have apart : ∀ q, (Action.X86_64.loan u).Contains q → ¬ EmitDone.X86_64.LocalWrite u q := by
    rw [queue]
    intro q member localWrite
    exact (data_region o.space (.inr (.inr member))).2.2 (call.nested o localWrite)
  have loanOk : (Region.mk (Action.X86_64.buffer u) i.capacity).Valid := by
    rw [facts.buffer,← ready.room.1]
    exact valid.actions.1
  have back := text_outside o.space (.inl map.resume)
  have df : u.flags.df = false := by
    have eq := call.fixed.trans parent.fixed
    simp only [fixedRegs,Crypto.X86_64.platformState,Prod.mk.injEq] at eq
    exact eq.2.2.2.2.2.trans o.direction
  have slot : (EmitDone.X86_64.returnSlot u).Valid := by
    change u.regs.rsp.toNat + 8 ≤ 2^64
    rw [call.sp]
    exact (link_inside o.envelope o.space o.arch).1
  exact {
    running := call.live
    forward := df
    image := map.image
    actionImage := map.actionImage
    zeroImage := map.zeroImage
    copyImage := map.copyImage
    codeValid := map.codeValid
    codeBelow := map.codeBelow
    stackLower := (call.done_stack o).2.2
    stackAligned := (call.bounds o).2.2
    resumedSPCanonical := map.resumedSPCanonical
    returnCanonical := map.returnCanonical
    returnExec := map.returnExec
    returnApart := by
      intro r hr
      simp only [List.mem_cons] at hr
      rcases hr with rfl|rfl|rfl|hr
      · exact fun hit => back.1 (call.nested o (.inl hit))
      · exact fun hit => back.1 (call.nested o (.inr hit))
      · rw [queue]; exact back.2
      · exact map.returnApart r hr
    codeGrant := map.codeGrant
    stackGrant := map.stackGrant
    readValid := by
      intro r hr
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
      rcases hr with rfl|rfl
      · exact source
      · exact slot
    readGrant := map.readGrant
    contextValid := by rw [facts.scratch]; exact (context_room valid).1
    bufferValid := loanOk
    capacityHeader := facts.capacity
    usedFits := by rw [facts.count]; exact ready.room.2.1
    usedAligned := by rw [facts.count]; exact ready.room.2.2
    actionGrant := map.actionGrant
    stacksApart := by
      intro r hr
      have free : ∀ q, r.Contains q → ¬ EmitDone.X86_64.LocalWrite u q := by
        rcases List.mem_cons.mp hr with rfl|hr
        · exact apart
        · exact fun q hit => (safe r hr q hit).1
      exact ⟨fun q hit member => free q hit (.inl member),fun q hit member => free q hit (.inr member)⟩
    bufferApart := fun r hr q hit => (safe r hr q hit).2 }

end Discv5.LookupAdvance.X86_64

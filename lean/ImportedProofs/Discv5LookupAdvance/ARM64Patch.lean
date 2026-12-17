import ImportedProofs.Discv5LookupAdvance.Preserve
import ImportedProofs.Discv5LookupAdvance.ARM64Exit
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

theorem clear_active (o : Start l i peers d code initial)
    (h : Pinned l i code initial (sitePC initial.pc 66) s)
    (closing : Closing l i d code initial.mem s.mem)
    (guard : Guard initial s)
    (grant : s.mem.canWrite ((lookupArea l i.lookup).base+32) 8 = true) :
    let t := deactivate initial.pc (lookupArea l i.lookup).base s
    Replay initial.pc (continuation initial) s (deactivateTrace initial.pc (lookupArea l i.lookup).base) t ∧
      Pinned l i code initial (sitePC initial.pc 67) t ∧
      Emitting l i d code initial.mem t.mem ∧
      KeepQueue l s.mem t.mem := by
  let t := deactivate initial.pc (lookupArea l i.lookup).base s
  have cell : SendMessage.Within (activeField l i.lookup) l.stateArea := by
    have area := lookup_inside o.space.valid i.lookup
    exact (active_inside o.space.valid i.lookup).trans area
  have sep : ∀ r < 8, ¬(callerCode initial).Contains (((lookupArea l i.lookup).base+32)+BitVec.ofNat 64 r) := by
    intro r hr bad
    apply (o.space.text _ (.inl (o.image _ bad))).2
    apply Or.inr
    apply Or.inl
    apply cell.2
    exact mem_byte cell.1 hr
  obtain ⟨path,ct⟩ := deactivate_run o.entry (h.cursor o guard) h.lookup grant sep
  have write : Closed l code i.lookup s.mem t.mem :=
    RequestDispatch.ARM64.store8 s.mem ((lookupArea l i.lookup).base+32) 0
  have same := (Closed.change write o.space).text o.space cell
  have kept : Pinned l i code initial (sitePC initial.pc 67) t := by
    refine ⟨ct.pc,h.sp,h.work,
      h.fixed,h.live,?_,h.lookup⟩
    intro q hit
    exact (same q (.inl hit)).trans (h.frame q hit)
  exact ⟨path,kept,closing.clear write,edit_queue o.space (write.change o.space) cell⟩

theorem set_pending (o : Start l i peers d code initial)
    (h : Focus l i code initial j progress (sitePC initial.pc 57) s)
    (guard : Guard initial s)
    (grant : s.mem.canWrite ((candidateArea l i.lookup j).base+104) 8 = true) :
    let t := markPending initial.pc (candidateArea l i.lookup j).base s
    Replay initial.pc (continuation initial) s (markPendingTrace initial.pc (candidateArea l i.lookup j).base) t ∧
      Searching l i code initial j.val progress (sitePC initial.pc 59) t ∧
      Marked l (loan l code) i.lookup j s.mem t.mem := by
  let t := markPending initial.pc (candidateArea l i.lookup j).base s
  have cell : SendMessage.Within (flagArea l i.lookup j) l.stateArea := by
    have area := lookup_inside o.space.valid i.lookup
    exact (flag_in j area.1).trans area
  have sep : ∀ r < 8, ¬(callerCode initial).Contains (((candidateArea l i.lookup j).base+104)+BitVec.ofNat 64 r) := by
    intro r hr bad
    apply (o.space.text _ (.inl (o.image _ bad))).2
    apply Or.inr
    apply Or.inl
    apply cell.2
    rw [← flag_base]
    exact mem_byte cell.1 hr
  obtain ⟨path,ct⟩ := markPending_run o.entry (h.toPinned.cursor o guard) h.atNode grant sep
  have write : Marked l (loan l code) i.lookup j s.mem t.mem :=
    RequestDispatch.ARM64.store8 s.mem ((candidateArea l i.lookup j).base+104) 1
  have same := (Marked.change write o.space).text o.space cell
  have kept : Pinned l i code initial (sitePC initial.pc 59) t := by
    refine ⟨ct.pc,h.sp,h.work,
      h.fixed,h.live,?_,h.lookup⟩
    intro q hit
    exact (same q (.inl hit)).trans (h.frame q hit)
  exact ⟨path,⟨⟨kept,h.tag⟩,
    h.posReg,h.totalReg,
    h.heldReg⟩,write⟩

end Discv5.LookupAdvance.ARM64

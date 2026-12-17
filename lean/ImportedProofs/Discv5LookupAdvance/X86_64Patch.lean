import ImportedProofs.Discv5LookupAdvance.Preserve
import ImportedProofs.Discv5LookupAdvance.X86_64Exit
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

theorem clear_active (o : Start l i peers d code initial)
    (h : Pinned l i code initial (sitePC initial.rip 62) s)
    (closing : Closing l i d code (byteView initial.mem) (byteView s.mem))
    (guard : Guard initial s) :
    let t := deactivate initial.rip (lookupArea l i.lookup).base s
    Replay initial.rip (continuation initial) s (deactivateTrace initial.rip (lookupArea l i.lookup).base) t ∧
      Pinned l i code initial (sitePC initial.rip 63) t ∧
      Emitting l i d code (byteView initial.mem) (byteView t.mem) ∧
      KeepQueue l (byteView s.mem) (byteView t.mem) := by
  let t := deactivate initial.rip (lookupArea l i.lookup).base s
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
  obtain ⟨path,ct⟩ := deactivate_run o.entry (h.cursor o guard) h.lookup sep
  have write : Closed l code i.lookup (byteView s.mem) (byteView t.mem) :=
    RequestDispatch.X86_64.store8 s.mem ((lookupArea l i.lookup).base+32) 0
  have same := (Closed.change write o.space).text o.space cell
  have kept : Pinned l i code initial (sitePC initial.rip 63) t := by
    refine ⟨ct.pc,h.sp,h.work,
      h.fixed,h.live,?_,h.lookup⟩
    intro q hit outside
    exact (same q (.inl hit)).trans (h.frame q hit outside)
  exact ⟨path,kept,closing.clear write,edit_queue o.space (write.change o.space) cell⟩

theorem set_pending (o : Start l i peers d code initial)
    (h : Focus l i code initial j progress (sitePC initial.rip 53) s)
    (guard : Guard initial s) :
    let t := markPending initial.rip (candidateArea l i.lookup j).base s
    Replay initial.rip (continuation initial) s (markPendingTrace initial.rip (candidateArea l i.lookup j).base) t ∧
      Searching l i code initial j.val progress (sitePC initial.rip 54) t ∧
      Marked l (loan l code) i.lookup j (byteView s.mem) (byteView t.mem) := by
  let t := markPending initial.rip (candidateArea l i.lookup j).base s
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
  obtain ⟨path,ct⟩ := markPending_run o.entry (h.toPinned.cursor o guard) h.atNode sep
  have write : Marked l (loan l code) i.lookup j (byteView s.mem) (byteView t.mem) :=
    RequestDispatch.X86_64.store8 s.mem ((candidateArea l i.lookup j).base+104) 1
  have same := (Marked.change write o.space).text o.space cell
  have kept : Pinned l i code initial (sitePC initial.rip 54) t := by
    refine ⟨ct.pc,h.sp,h.work,
      h.fixed,h.live,?_,h.lookup⟩
    intro q hit outside
    exact (same q (.inl hit)).trans (h.frame q hit outside)
  refine ⟨path,⟨⟨kept,?_⟩,
    h.posReg,h.totalReg,
    h.heldReg⟩,write⟩
  have slot : PacketEncode.SameBytes (byteView s.mem) (byteView t.mem) (outer l) :=
    ⟨o.envelope.outer_valid,fun q hit => same q (.inl (.inr hit))⟩
  have tag := h.tag
  have pos := h.toPinned.slot_base o
  change t.mem.readSize .q s.regs.rsp = _
  rw [byteView_read64,pos,slot.first (by unfold outer; rw [o.arch]; change 8 ≤ 80; decide)]
  rw [byteView_read64,pos] at tag
  exact tag

end Discv5.LookupAdvance.X86_64

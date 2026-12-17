import ImportedProofs.Discv5LookupAdvance.X86_64Delay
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

def finishEvents (base : Address) (l : Layout) (i : Input) :=
  askTrace base (lookupArea l i.lookup).base ++ outstandingTrace base

def finishSite (pr : Progress) :=
  outstandingNext (BitVec.ofNat 64 pr.pending) (BitVec.ofNat 64 pr.held)

theorem still_running (fit : progress.Fits i.candidates.length)
    (size : i.candidates.length ≤ 16) (waits : ¬progress.complete) :
    finishSite progress = 67 := by
  have nz : (BitVec.ofNat 64 progress.pending ||| BitVec.ofNat 64 progress.held) ≠ 0#64 := by
    intro eq
    obtain ⟨left,right⟩ := BitVec.or_eq_zero_iff.mp eq
    apply waits
    constructor
    · rw [← small_word fit.1,left]; rfl
    · rw [← small_word (fit.2.trans size),right]; rfl
  simp [finishSite,outstandingNext,nz]

theorem all_done (quiet : progress.complete) : finishSite progress = 62 := by
  rw [finishSite,quiet.1,quiet.2]
  rfl

theorem finish_scan (o : Start l i peers d code initial)
    (h : Searching l i code initial i.candidates.length progress (sitePC initial.rip 32) s)
    (data : Round l i peers (byteView initial.mem) d code progress i.candidates.length (byteView s.mem))
    (guard : Guard initial s) :
    ∃ t, Replay initial.rip (continuation initial) s (finishEvents initial.rip l i) t ∧
      Pinned l i code initial (sitePC initial.rip (finishSite progress)) t ∧
      Round l i peers (byteView initial.mem) d code progress i.candidates.length (byteView t.mem) ∧
      (byteView t.mem) = (byteView s.mem) := by
  let n := BitVec.ofNat 64 i.candidates.length
  let u := askState initial.rip n n s
  have keep := travel_askState s initial.rip n n
  obtain ⟨a,cu⟩ := ask_bound o h.toIndexed h.posReg data.table.header guard
  rw [ask_last] at cu
  obtain ⟨last,ct⟩ := outstanding_run o.entry (cu.toPinned.cursor o guard)
    (keep.total.trans h.totalReg) (keep.held.trans h.heldReg) (o.valid 67)
  have step := travel_outstandingState u initial.rip (BitVec.ofNat 64 progress.pending) (BitVec.ofNat 64 progress.held)
  have atEnd := step.pins (u := (sitePC initial.rip (finishSite progress))) cu ct.pc
  exact ⟨_,a.append last,atEnd.toPinned,data,rfl⟩

end Discv5.LookupAdvance.X86_64

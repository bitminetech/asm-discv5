import ImportedProofs.Discv5LookupAdvance.ARM64Delay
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

def finishEvents (base : Address) (l : Layout) (i : Input) :=
  askTrace base (lookupArea l i.lookup).base ++ outstandingTrace base

def finishSite (pr : Progress) :=
  outstandingNext (BitVec.ofNat 64 pr.pending) (BitVec.ofNat 64 pr.held)

theorem still_running (fit : progress.Fits i.candidates.length)
    (size : i.candidates.length ≤ 16) (waits : ¬progress.complete) :
    finishSite progress = 71 := by
  have nz : (BitVec.ofNat 64 progress.pending ||| BitVec.ofNat 64 progress.held) ≠ 0#64 := by
    intro eq
    obtain ⟨left,right⟩ := BitVec.or_eq_zero_iff.mp eq
    apply waits
    constructor
    · rw [← small_word fit.1,left]; rfl
    · rw [← small_word (fit.2.trans size),right]; rfl
  simp [finishSite,outstandingNext,nz]

theorem all_done (quiet : progress.complete) : finishSite progress = 66 := by
  rw [finishSite,quiet.1,quiet.2]
  rfl

theorem finish_scan (o : Start l i peers d code initial)
    (h : Searching l i code initial i.candidates.length progress (sitePC initial.pc 35) s)
    (data : Round l i peers initial.mem d code progress i.candidates.length s.mem)
    (guard : Guard initial s)
    (grant : s.mem.canRead ((lookupArea l i.lookup).base+48) 8 = true) :
    ∃ t, Replay initial.pc (continuation initial) s (finishEvents initial.pc l i) t ∧
      Pinned l i code initial (sitePC initial.pc (finishSite progress)) t ∧
      Round l i peers initial.mem d code progress i.candidates.length t.mem ∧
      t.mem = s.mem := by
  let n := BitVec.ofNat 64 i.candidates.length
  let u := askState initial.pc n n s
  have keep := travel_askState s initial.pc n n
  obtain ⟨a,cu⟩ := ask_bound o h.toIndexed h.posReg data.table.header guard grant
  rw [ask_last] at cu
  obtain ⟨last,ct⟩ := outstanding_run o.entry (cu.toPinned.cursor o guard)
    (keep.total.trans h.totalReg) (keep.held.trans h.heldReg)
  have step := travel_outstandingState u initial.pc (BitVec.ofNat 64 progress.pending) (BitVec.ofNat 64 progress.held)
  have atEnd := step.pins (u := (sitePC initial.pc (finishSite progress))) cu ct.pc
  exact ⟨_,a.append last,atEnd.toPinned,data,rfl⟩

end Discv5.LookupAdvance.ARM64

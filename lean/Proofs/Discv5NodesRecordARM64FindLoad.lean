import Proofs.Discv5NodesRecordARM64Outer
import Proofs.Discv5NodesRecordARM64FindAccess

namespace Discv5.NodesRecord.ARM64
open Discv5.Baseline
open Discv5.OnAddNode.ARM64 (reader)
open Arm64

set_option maxRecDepth 12000
set_option maxHeartbeats 2400000

open Discv5.OnAddNode (Inside)
open Discv5.CandidateFind.ARM64

structure FindMap (l : Layout) (s : State) (ret : Discv5.Baseline.Address) : Prop where
  caller : CandidateFind.ARM64.ImageLoaded s.pc s.mem
  callee : Model.ByteEqual.ARM64.ImageLoaded (target s.pc) s.mem
  valid : (CandidateFind.ARM64.callerCode s).Valid
  child : (calleeCode s).Valid
  below : 11456 ≤ s.pc.toNat
  apart : (calleeCode s).Disjoint (CandidateFind.ARM64.callerCode s)
  code : (CandidateFind.ARM64.callerCode s).Disjoint l.childStack
  other : (calleeCode s).Disjoint l.childStack
  separateReturn : ¬(CandidateFind.ARM64.callerCode s).Contains ret ∧
      ¬(calleeCode s).Contains ret
  align : ret.toNat % 4 = 0
  exec : s.mem.canExec ret 4 = true

/-- Static placement and platform permissions, independent of mutable data. -/
structure FindLoad (l : Layout) (initial : State) : Prop where
  scratch : ReadLoan initial.mem l.workspace
  state : ReadLoan initial.mem l.stateRegion
  read : ReadLoan initial.mem l.childStack
  write : WriteLoan initial.mem l.childStack
  mapped : ∀ s : State, s.pc = NodesRecord.ARM64.childPC initial.pc .find →
    (∀ a, s.mem.perm a = initial.mem.perm a) → Outer l initial s →
    FindMap l s (sitePC initial.pc 96)

theorem find_access {l : Layout}
    {initial s : State} {request : Request} {idx : Nat} (v : l.Valid)
    (h : HeaderEntry l initial) (load : FindLoad l initial)
    (keep : Retained l initial s)
    (reads : Reads initial.mem s.mem)
    (pc : s.pc = NodesRecord.ARM64.childPC initial.pc .find) (ra : returnPC s = sitePC initial.pc 96)
    (slot : l.lookupIndex = some idx)
    (prior : Initial l (reader initial) request)
    (before : Unchanged l (reader s) (reader initial))
    (running : s.status = .Running)
    (sp : s.sp = l.childSP)
    (row : lookup s = l.lookup)
    (query : needle s = l.view.base) :
    CandidateFind.ARM64.Entry s := by
  have image := load.mapped s pc keep.perm (keep.external v h)
  have back := ra
  exact find_entry v h.target slot prior before running sp
    row query image.caller
    image.callee image.valid image.child
    image.below image.apart image.code
    image.other (reads.loan load.scratch) (reads.loan load.state)
    (reads.loan load.read) (keep.write load.write) (by rw [back]; exact image.separateReturn)
    (by rw [back]; exact image.align) (by rw [back]; exact image.exec)

end Discv5.NodesRecord.ARM64

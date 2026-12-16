import Proofs.Discv5NodesRecordARM64Outer
import Proofs.Discv5NodesRecordARM64InsertAccess

namespace Discv5.NodesRecord.ARM64
open Discv5.Baseline
open Discv5.OnAddNode.ARM64 (reader)
open Arm64

set_option maxRecDepth 12000
set_option maxHeartbeats 2400000

open Discv5.OnAddNode (Inside)
open Discv5.CandidateInsert.ARM64

structure InsertMap (l : Layout) (s : State) (ret : Discv5.Baseline.Address) : Prop where
  callerImage : CandidateInsert.ARM64.ImageLoaded s.pc s.mem
  equalImage : Discv5.Model.ByteEqual.ARM64.ImageLoaded (equalAddress s.pc) s.mem
  findImage : Discv5.CandidateFind.ARM64.ImageLoaded (findAddress s.pc) s.mem
  closerImage : Discv5.Model.Closer.ARM64.ImageLoaded (closerAddress s.pc) s.mem
  copyImage : Discv5.Copy.ARM64.ImageLoaded (copyAddress s.pc) s.mem
  codeBelow : 11776 ≤ s.pc.toNat
  codeValid : ∀ r ∈ code s.pc, r.Valid
  safe : ∀ r ∈ code s.pc, r.Disjoint l.childStack ∧ r.Disjoint l.stateRegion
  align : ret.toNat % 4 = 0
  exec : s.mem.canExec ret 4 = true
  outside : ∀ i < 4, let a := ret + BitVec.ofNat 64 i
      (∀ r ∈ code s.pc, ¬r.Contains a) ∧ ¬l.childStack.Contains a ∧ ¬l.stateRegion.Contains a

/-- Static placement and platform permissions, independent of mutable data. -/
structure InsertLoad (l : Layout) (initial : State) : Prop where
  read : ReadLoan initial.mem l.childStack
  write : WriteLoan initial.mem l.childStack
  scratchRead : ReadLoan initial.mem l.workspace
  stateRead : ReadLoan initial.mem l.stateRegion
  stateWrite : WriteLoan initial.mem l.stateRegion
  mapped : ∀ s : State, s.pc = NodesRecord.ARM64.childPC initial.pc .insert →
    (∀ a, s.mem.perm a = initial.mem.perm a) → Outer l initial s →
    InsertMap l s (sitePC initial.pc 106)

theorem insert_access {l : Layout}
    {initial s : State} {idx : Nat} (v : l.Valid)
    (h : HeaderEntry l initial) (load : InsertLoad l initial)
    (keep : Retained l initial s)
    (reads : Reads initial.mem s.mem)
    (pc : s.pc = NodesRecord.ARM64.childPC initial.pc .insert) (ra : returnPC s = sitePC initial.pc 106)
    (slot : l.lookupIndex = some idx)
    (sp : s.sp = l.childSP)
    (work : scratch s = l.workspace.base)
    (row : lookup s = l.lookup)
    (buf : node s = l.view.base)
    (ptr : (reader s).word (l.workspace.base+8#64) = l.state)
    (bound : peerCount (reader s) l.lookup ≤ 16)
    (live : s.status = .Running) :
    CandidateInsert.ARM64.Entry s := by
  have image := load.mapped s pc keep.perm (keep.external v h)
  have back := ra
  exact insert_entry v h.target slot sp work row buf
    ptr bound live
    image.callerImage image.equalImage image.findImage
    image.closerImage image.copyImage image.codeBelow
    image.codeValid image.safe (reads.loan load.read)
    (keep.write load.write) (reads.loan load.scratchRead) (reads.loan load.stateRead)
    (keep.write load.stateWrite) (by rw [back]; exact image.align) (by rw [back]; exact image.exec)
    (by rw [back]; exact image.outside)

end Discv5.NodesRecord.ARM64

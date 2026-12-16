import Proofs.Discv5NodesRecordARM64Outer
import Proofs.Discv5NodesRecordARM64EmitAccess

namespace Discv5.NodesRecord.ARM64
open Discv5.Baseline
open Discv5.OnAddNode (RecordAt word64)
open Discv5.OnAddNode.ARM64 (reader atBase load64)
open Discv5.EmitFound.ARM64
open Arm64

set_option maxRecDepth 14000
set_option maxHeartbeats 1800000


structure EmitMap (l : Layout) (s : State) (ret : Discv5.Baseline.Address) : Prop where
  callerImage : EmitFound.ARM64.ImageLoaded s.pc s.mem
  actionImage : Discv5.Action.ARM64.ImageLoaded (actionPC s.pc) s.mem
  zeroImage : Discv5.Zero.ARM64.ImageLoaded (Discv5.Action.ARM64.childBase (actionPC s.pc)) s.mem
  copyImage : Discv5.Copy.ARM64.ImageLoaded (copyPC s.pc) s.mem
  codeValid : ∀ r ∈ imageRegions s, r.Valid
  codeBelow : 10496 ≤ s.pc.toNat
  code : ∀ t ∈ imageRegions s, t.Disjoint l.childStack ∧ t.Disjoint l.actions
  align : ret.toNat % 4 = 0
  exec : s.mem.canExec ret 4 = true
  outside : ∀ t ∈ imageRegions s, ¬t.Contains ret
  safe : ∀ i < 4, let a := ret + BitVec.ofNat 64 i
      ¬l.childStack.Contains a ∧ ¬l.actions.Contains a

/-- Static placement and platform permissions, independent of mutable data. -/
structure EmitLoad (l : Layout) (initial : State) : Prop where
  read : ReadLoan initial.mem l.childStack
  write : WriteLoan initial.mem l.childStack
  scratchRead : ReadLoan initial.mem l.workspace
  actionRead : ReadLoan initial.mem l.actions
  actionWrite : initial.mem.canWrite l.actions.base l.actions.size = true
  mapped : ∀ s : State, s.pc = NodesRecord.ARM64.childPC initial.pc .emit →
    (∀ a, s.mem.perm a = initial.mem.perm a) → Outer l initial s →
    EmitMap l s (sitePC initial.pc 99)

theorem emit_access {l : Layout}
    {initial s : State} {prior : OnAddNode.Reader} {wire : ByteArray} {r : ENRDecode.CheckedRecord} (v : l.Valid)
    (h : HeaderEntry l initial) (load : EmitLoad l initial)
    (keep : Retained l initial s)
    (reads : Reads initial.mem s.mem)
    (pc : s.pc = NodesRecord.ARM64.childPC initial.pc .emit) (ra : EmitFound.ARM64.continuation s = sitePC initial.pc 99)
    (sp : s.sp = l.childSP)
    (work : scratch s = l.workspace.base)
    (small : wire.size ≤ 300)
    (encoded : r.record.encode = .ok wire)
    (record : RecordAt (recordView l s.mem.read8) wire)
    (queue : QueueReady l prior)
    (buffer : Action.ARM64.buffer s = l.actions.base)
    (cap : Action.ARM64.capacity s = l.actions.size)
    (used : Action.ARM64.used s = usedAt l prior)
    (running : s.status = .Running) :
    EmitFound.ARM64.Entry l.actions.size s := by
  have image := load.mapped s pc keep.perm (keep.external v h)
  have back := ra
  exact emit_entry (r := r) v h.target sp work small encoded record
    queue buffer cap
    used running image.callerImage
    image.actionImage image.zeroImage image.copyImage
    image.codeValid image.codeBelow image.code
    (reads.loan load.read) (keep.write load.write) (reads.loan load.scratchRead)
    (reads.loan load.actionRead) (by rw [Memory.canWrite,same_grant keep.perm]; exact load.actionWrite) (by rw [back]; exact image.align)
    (by rw [back]; exact image.exec) (by rw [back]; exact image.outside) (by rw [back]; exact image.safe)

end Discv5.NodesRecord.ARM64

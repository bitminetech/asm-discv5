import Proofs.Discv5NodesRecordX86_64Outer
import Proofs.Discv5NodesRecordX86_64EmitAccess

namespace Discv5.NodesRecord.X86_64
open Discv5.Baseline
open Discv5.OnAddNode (RecordAt word64)
open Discv5.OnAddNode.X86_64 (reader atBase load64)
open Discv5.EmitFound.X86_64
open X86

set_option maxRecDepth 14000
set_option maxHeartbeats 1800000


structure EmitMap (l : Layout) (grants : EmitFound.X86_64.Grants) (s : Cpu) (ret : Discv5.Baseline.Address) : Prop where
  image : EmitFound.X86_64.ImageLoaded s.rip s.mem
  actionImage : Discv5.Action.X86_64.ImageLoaded (actionPC s.rip) s.mem
  zeroImage : Discv5.Zero.X86_64.ImageLoaded (zeroPC s.rip) s.mem
  copyImage : Discv5.Copy.X86_64.ImageLoaded (copyPC s.rip) s.mem
  codeValid : ∀ r ∈ imageRegions s, r.Valid
  codeBelow : 10192 ≤ s.rip.toNat
  code : ∀ t ∈ imageRegions s, t.Disjoint l.childStack ∧ t.Disjoint l.actions
  resume : canonical l.saved.base = true
  canon : canonical ret = true
  exec : grants.executable ret
  outside : ∀ t ∈ imageRegions s, ¬t.Contains ret
  safe : ¬l.childStack.Contains ret ∧
      ¬l.actions.Contains ret
  codeGrant : ∀ t ∈ imageRegions s, ∀ a, t.Contains a → grants.executable a ∧ canonical a = true
  read : ∀ a, l.workspace.Contains a ∨ l.stack.Contains a → grants.readable a ∧ canonical a = true
  write : ∀ a, l.childStack.Contains a → grants.writable a
  actions : ∀ a, l.actions.Contains a → grants.readable a ∧ grants.writable a ∧ canonical a = true

/-- Static placement and platform permissions, independent of mutable data. -/
structure EmitLoad (l : Layout) (grants : EmitFound.X86_64.Grants) (initial : Cpu) : Prop where
  clear : initial.flags.df = false
  mapped : ∀ s : Cpu, s.rip = NodesRecord.X86_64.childPC initial.rip .emit →
    Outer l initial s →
    EmitMap l grants s (sitePC initial.rip 87)

theorem emit_access {l : Layout} {d : Descriptor l} {grants : EmitFound.X86_64.Grants}
    {initial s : Cpu} {prior : OnAddNode.Reader} {wire : ByteArray} {r : ENRDecode.CheckedRecord} (v : l.Valid)
    (h : HeaderEntry l initial) (load : EmitLoad l grants initial)
    (keep : Retained d initial s)
    (df : s.flags.df = initial.flags.df)
    (pc : s.rip = NodesRecord.X86_64.childPC initial.rip .emit) (ra : EmitFound.X86_64.continuation s = sitePC initial.rip 87)
    (sp : s.regs.rsp = l.childSP)
    (work : s.regs.rdi = l.workspace.base)
    (small : wire.size ≤ 300)
    (encoded : r.record.encode = .ok wire)
    (record : RecordAt (recordView l s.mem.read) wire)
    (queue : QueueReady l prior)
    (buffer : Action.X86_64.buffer s = l.actions.base)
    (cap : Action.X86_64.capacity s = l.actions.size)
    (used : Action.X86_64.used s = usedAt l prior)
    (running : s.ms = none) :
    EmitFound.X86_64.Entry grants l.actions.size s := by
  have image := load.mapped s pc (keep.external v h)
  have back := ra
  exact emit_entry (r := r) v h.target sp work small encoded record
    queue buffer cap
    used running (df.trans load.clear)
    image.image image.actionImage image.zeroImage
    image.copyImage image.codeValid image.codeBelow
    image.code image.resume (by rw [back]; exact image.canon)
    (by rw [back]; exact image.exec) (by rw [back]; exact image.outside) (by rw [back]; exact image.safe)
    image.codeGrant image.read image.write
    image.actions

end Discv5.NodesRecord.X86_64

import Proofs.Discv5NodesRecordRISCV64Outer
import Proofs.Discv5NodesRecordRISCV64EmitAccess

namespace Discv5.NodesRecord.RISCV64
open Discv5.Baseline
open Discv5.OnAddNode (RecordAt word64)
open Discv5.OnAddNode.RISCV64 (reader atBase load64)
open Discv5.EmitFound.RISCV64
open LeanRV64D Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement view savedGpr)

set_option maxRecDepth 14000
set_option maxHeartbeats 1800000


structure EmitMap (l : Layout) (p : Placement) (s : Machine) (addr : Discv5.Baseline.Address) (ret : Discv5.Baseline.Address) : Prop where
  alignment : addr.toNat % 4 = 0
  callerValid : (EmitFound.RISCV64.callerCode addr).Valid
  callerLoaded : EmitFound.RISCV64.Loaded (view p s) addr
  actionValid : (Discv5.Action.RISCV64.callerCode (actionPC addr)).Valid
  actionLoaded : Discv5.Action.RISCV64.Loaded p s (actionPC addr)
  zeroValid : (Discv5.Action.RISCV64.calleeCode (actionPC addr)).Valid
  zeroLoaded : Discv5.Zero.RISCV64.CodeLoaded (Discv5.Action.RISCV64.zeroPlacement p) s (Discv5.Action.RISCV64.target (actionPC addr))
  copyValid : (Discv5.Copy.RISCV64.codeRegion (copyPC addr)).Valid
  copyLoaded : Discv5.Copy.RISCV64.CodeLoaded (copyPlacement p) (copyPC addr) s
  codeBelow : 9184 ≤ addr.toNat
  code : ∀ a, TextLoan addr a → ¬l.childStack.Contains a ∧ ¬l.actions.Contains a
  align : ret.toNat % 2 = 0
  exec : p.executable ret
  apart : ¬TextLoan addr ret ∧ ¬l.childStack.Contains ret ∧ ¬l.actions.Contains ret

/-- Static placement and platform permissions, independent of mutable data. -/
structure EmitLoad (l : Layout) (p : Placement) (initial : Machine) (base : Discv5.Baseline.Address) : Prop where
  mapped : ∀ s : Machine, Live p initial s →
    Outer l p initial s →
    EmitMap l p s (NodesRecord.RISCV64.childPC base .emit) (sitePC base 118)
  linux : ∀ s : Machine, Live p initial s → s.regs.get? .x2 = some l.childSP →
    s.regs.get? .x10 = some l.workspace.base → Action.RISCV64.buffer p s = l.actions.base → Action.RISCV64.capacity p s = l.actions.size →
    ∀ wire : ByteArray, wire.size ≤ 300 → RecordAt (recordView l (view p s).byteAt) wire →
    ∀ prior, Action.RISCV64.used p s = usedAt l prior → Action.bufferHeader + usedAt l prior ≤ l.actions.size →
    usedAt l prior % 8 = 0 → EmitFound.RISCV64.Boundary p s (NodesRecord.RISCV64.childPC base .emit)

theorem emit_access {l : Layout} {p : Placement} {base : Discv5.Baseline.Address}
    {initial s : Machine} {prior : OnAddNode.Reader} {wire : ByteArray} {r : ENRDecode.CheckedRecord} (v : l.Valid)
    (h : HeaderEntry l p initial base) (load : EmitLoad l p initial base)
    (keep : Retained l p base initial s)
    (live : Live p initial s)
    (pc : s.regs.get? .PC = some (NodesRecord.RISCV64.childPC base .emit)) (ra : s.regs.get? .x1 = some (sitePC base 118))
    (sp : s.regs.get? .x2 = some l.childSP)
    (work : Action.RISCV64.argScratch s = l.workspace.base)
    (small : wire.size ≤ 300)
    (encoded : r.record.encode = .ok wire)
    (record : RecordAt (recordView l (view p s).byteAt) wire)
    (queue : QueueReady l prior)
    (buffer : Action.RISCV64.buffer p s = l.actions.base)
    (cap : Action.RISCV64.capacity p s = l.actions.size)
    (used : Action.RISCV64.used p s = usedAt l prior)
    (scratchReg : s.regs.get? .x10 = some l.workspace.base)
    (saved : ∀ i < 13, ∃ value, savedGpr s i = some value) :
    EmitFound.RISCV64.Entry p l.actions.size s (NodesRecord.RISCV64.childPC base .emit) := by
  have image := load.mapped s live (keep.external h)
  have back : link s = sitePC base 118 := by simp [link,ra]
  exact emit_entry (r := r) v h.target sp work small encoded record
    queue buffer cap
    used (load.linux s live sp scratchReg buffer cap wire small record prior used queue.fits queue.aligned) pc
    image.alignment image.callerValid image.callerLoaded
    image.actionValid image.actionLoaded image.zeroValid
    image.zeroLoaded image.copyValid image.copyLoaded
    image.codeBelow scratchReg image.code
    (by rw [back]; exact ra) (by rw [back]; exact image.align) (by rw [back]; exact image.exec)
    (by rw [back]; exact image.apart) saved

end Discv5.NodesRecord.RISCV64

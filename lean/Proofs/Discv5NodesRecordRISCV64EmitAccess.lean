import Proofs.Discv5NodesRecordRISCV64EmitInputs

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

variable {l : Layout} {p : Placement} {s : Machine} {wire : ByteArray} {r : ENRDecode.CheckedRecord}

open Discv5.OnAddNode (Inside)

open Discv5.Bucket.RISCV64 (stackPointer)

theorem emit_entry {base : Address} {prior : OnAddNode.Reader}
    (v : l.Valid) (arch : l.target = .riscv64)
    (sp : s.regs.get? .x2 = some l.childSP)
    (work : Action.RISCV64.argScratch s = l.workspace.base)
    (small : wire.size ≤ 300) (encoded : r.record.encode = .ok wire)
    (record : RecordAt (recordView l (view p s).byteAt) wire)
    (queue : QueueReady l prior)
    (buffer : Action.RISCV64.buffer p s = l.actions.base)
    (cap : Action.RISCV64.capacity p s = l.actions.size)
    (used : Action.RISCV64.used p s = usedAt l prior)
    (platform : EmitFound.RISCV64.Boundary p s base)
    (pc : s.regs.get? .PC = some base)
    (alignment : base.toNat % 4 = 0)
    (callerValid : (EmitFound.RISCV64.callerCode base).Valid)
    (callerLoaded : EmitFound.RISCV64.Loaded (view p s) base)
    (actionValid : (Discv5.Action.RISCV64.callerCode (actionPC base)).Valid)
    (actionLoaded : Discv5.Action.RISCV64.Loaded p s (actionPC base))
    (zeroValid : (Discv5.Action.RISCV64.calleeCode (actionPC base)).Valid)
    (zeroLoaded : Discv5.Zero.RISCV64.CodeLoaded (Discv5.Action.RISCV64.zeroPlacement p) s (Discv5.Action.RISCV64.target (actionPC base)))
    (copyValid : (Discv5.Copy.RISCV64.codeRegion (copyPC base)).Valid)
    (copyLoaded : Discv5.Copy.RISCV64.CodeLoaded (copyPlacement p) (copyPC base) s)
    (codeBelow : 9184 ≤ base.toNat)
    (scratchReg : s.regs.get? .x10 = some l.workspace.base)
    (code : ∀ a, TextLoan base a → ¬l.childStack.Contains a ∧ ¬l.actions.Contains a)
    (lr : s.regs.get? .x1 = some (link s))
    (align : (link s).toNat % 2 = 0) (exec : p.executable (link s))
    (apart : ¬TextLoan base (link s) ∧ ¬l.childStack.Contains (link s) ∧ ¬l.actions.Contains (link s))
    (saved : ∀ i < 13, ∃ value, savedGpr s i = some value) :
    EmitFound.RISCV64.Entry p l.actions.size s base := by
  obtain ⟨off,extent,len,head,data,id,ctx⟩ :=
    emit_inputs (r := r) (s := s) (p := p) v work small encoded record
  have room : 224 ≤ l.childSP.toNat :=
    Nat.le_trans (show 224 ≤ l.target.decoderBytes by rw [arch]; decide) (Layout.child_room v)
  have alignSP := Layout.child_alignment v
  rw [arch] at alignSP
  have loan : Action.RISCV64.bufferLoan p s = l.actions := by
    rw [Action.RISCV64.bufferLoan,buffer,cap]
  have fits : Action.bufferHeader + Action.RISCV64.used p s ≤ l.actions.size := by rw [used]; exact queue.fits
  have aligned : Action.RISCV64.used p s % 8 = 0 := by rw [used]; exact queue.aligned
  have valid : (Region.mk (Action.RISCV64.buffer p s) l.actions.size).Valid := by
    rw [buffer]; exact v.actionsValid
  have stk : stackPointer s = l.childSP := by simp [stackPointer,sp]
  have spill := emit_spill v arch sp
  have source {a : Address} (hit : EmitFound.RISCV64.ReadOnly p s a) := emit_readonly (r := r) (s := s) (p := p) v work small encoded record hit
  refine ⟨platform,pc,alignment,callerValid,callerLoaded,actionValid,actionLoaded,zeroValid,
    zeroLoaded,copyValid,copyLoaded,codeBelow,?_,?_,?_,?_,?_,?_,?_,?_,off,extent,len,?_,
    id.1,valid,?_,cap,fits,aligned,lr,align,exec,⟨apart.1,?_⟩,saved⟩
  · rw [stk]; exact sp
  · rw [stk]; exact alignSP
  · rw [stk]; exact room
  · intro a hit
    rw [loan]
    have k := spill a hit
    have whole := (Layout.stack_partition v).2.2.1.2 a k
    exact ⟨fun txt => (code a txt).1 k,fun x => v.workspaceStack a (source x) whole,
      fun act => v.actionsStack a act whole⟩
  · rw [loan]
    exact fun a hit => ⟨fun txt => (code a txt).2 hit,fun x => v.workspaceActions a (source x) hit⟩
  · rw [work]; exact scratchReg
  · rw [work]; exact (Layout.emit_extent v).2
  · rw [work]; exact (Layout.emit_extent v).1
  · rw [work]; exact v.workspaceAligned
  · rw [buffer]; exact v.actionsAligned
  · rw [CanWrite,loan]
    exact fun hit => hit.elim (fun k => apart.2.1 (spill _ k)) apart.2.2

end Discv5.NodesRecord.RISCV64

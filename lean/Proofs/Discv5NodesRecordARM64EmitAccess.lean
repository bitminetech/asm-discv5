import Proofs.Discv5NodesRecordARM64EmitInputs

namespace Discv5.NodesRecord.ARM64
open Discv5.Baseline
open Discv5.OnAddNode (RecordAt word64)
open Discv5.OnAddNode.ARM64 (reader atBase load64)
open Discv5.EmitFound.ARM64
open Arm64

set_option maxRecDepth 14000
set_option maxHeartbeats 1800000

variable {l : Layout} {s : State} {wire : ByteArray} {r : ENRDecode.CheckedRecord}

open Discv5.OnAddNode (Inside)


theorem emit_entry {prior : OnAddNode.Reader}
    (v : l.Valid) (arch : l.target = .arm64)
    (sp : s.sp = l.childSP)
    (work : scratch s = l.workspace.base)
    (small : wire.size ≤ 300) (encoded : r.record.encode = .ok wire)
    (record : RecordAt (recordView l s.mem.read8) wire)
    (queue : QueueReady l prior)
    (buffer : Action.ARM64.buffer s = l.actions.base)
    (cap : Action.ARM64.capacity s = l.actions.size)
    (used : Action.ARM64.used s = usedAt l prior)
    (running : s.status = .Running)
    (callerImage : EmitFound.ARM64.ImageLoaded s.pc s.mem)
    (actionImage : Discv5.Action.ARM64.ImageLoaded (actionPC s.pc) s.mem)
    (zeroImage : Discv5.Zero.ARM64.ImageLoaded (Discv5.Action.ARM64.childBase (actionPC s.pc)) s.mem)
    (copyImage : Discv5.Copy.ARM64.ImageLoaded (copyPC s.pc) s.mem)
    (codeValid : ∀ r ∈ imageRegions s, r.Valid)
    (codeBelow : 10496 ≤ s.pc.toNat)
    (code : ∀ t ∈ imageRegions s, t.Disjoint l.childStack ∧ t.Disjoint l.actions)
    (read : ReadLoan s.mem l.childStack) (write : WriteLoan s.mem l.childStack)
    (scratchRead : ReadLoan s.mem l.workspace)
    (actionRead : ReadLoan s.mem l.actions)
    (actionWrite : s.mem.canWrite l.actions.base l.actions.size = true)
    (align : (EmitFound.ARM64.continuation s).toNat % 4 = 0)
    (exec : s.mem.canExec (EmitFound.ARM64.continuation s) 4 = true)
    (outside : ∀ t ∈ imageRegions s, ¬t.Contains (EmitFound.ARM64.continuation s))
    (safe : ∀ i < 4, let a := EmitFound.ARM64.continuation s + BitVec.ofNat 64 i
      ¬l.childStack.Contains a ∧ ¬l.actions.Contains a) :
    EmitFound.ARM64.Entry l.actions.size s := by
  obtain ⟨off,extent,len,head,data,id,ctx,offset,length⟩ :=
    emit_inputs (r := r) (s := s) v work small encoded record
  have room : 192 ≤ l.childSP.toNat :=
    Nat.le_trans (show 192 ≤ l.target.decoderBytes by rw [arch]; decide) (Layout.child_room v)
  have alignSP := Layout.child_alignment v
  rw [arch] at alignSP
  have loan : Action.ARM64.loan s = l.actions := by
    rw [Action.ARM64.loan,buffer,cap]
  have fits : Action.bufferHeader + Action.ARM64.used s ≤ l.actions.size := by rw [used]; exact queue.fits
  have aligned : Action.ARM64.used s % 8 = 0 := by rw [used]; exact queue.aligned
  have valid : (Region.mk (Action.ARM64.buffer s) l.actions.size).Valid := by
    rw [buffer]; exact v.actionsValid
  have spill := EmitARM64.emit_spill v arch sp
  have stable {t : Region} (hit : t ∈ readRegions s) := emit_separate (r := r) (s := s) v work small encoded record code hit
  have stacks (t : Region) (hit : t ∈ Action.ARM64.loan s :: readRegions s) :
      t.Disjoint (EmitFound.ARM64.stack s) ∧ t.Disjoint (actionStack s) := by
    have sep : t.Disjoint l.childStack := by
      apply Layout.emit_separation v
      exact (List.mem_cons.mp hit).imp (fun eq => eq.trans loan) (fun hr => (stable hr).1)
    exact ⟨fun a h k => sep a h (spill a (.inl k)),fun a h k => sep a h (spill a (.inr k))⟩
  have apart (t : Region) (hit : t ∈ readRegions s) : t.Disjoint (Action.ARM64.loan s) := by
    rw [loan]; exact (stable hit).2
  have k : Inside (EmitFound.ARM64.stack s) l.childStack := by
    rw [EmitFound.ARM64.stack,sp]
    exact Layout.child_loan (n := 96) v (by rw [arch]; decide)
  have nested : Inside (actionStack s) l.childStack := by
    refine ⟨?_,fun a hit => spill a (.inr hit)⟩
    rw [actionStack,sp]
    have full := (Layout.child_loan (n := 192) v (by rw [arch]; decide)).1
    change (l.childSP-192#64).toNat + 192 ≤ 2^64 at full
    change (l.childSP-192#64).toNat + 96 ≤ 2^64
    omega
  refine ⟨running,callerImage,actionImage,zeroImage,copyImage,codeValid,codeBelow,?_,?_,
    read_block (r := EmitFound.ARM64.stack s) (read _ k),write _ k,
    read_block (r := actionStack s) (read _ nested),write _ nested,?_,off,extent,len,
    scratchRead _ offset,scratchRead _ id,scratchRead _ length,scratchRead _ data,
    ?_,scratchRead _ ctx,?_,?_,?_,?_,valid,cap,fits,aligned,?_,stacks,apart,align,exec,outside,?_⟩
  · rw [sp]; exact room
  · rw [sp]; exact alignSP
  · rw [work]; exact (Layout.emit_extent v).1
  · change s.readReg64 .x0 = l.workspace.base at work
    rw [work]; exact (Layout.emit_extent v).2
  · rw [Action.ARM64.countField,buffer]; exact actionRead _ (count_space v)
  · rw [buffer]; exact actionRead _ (Layout.queue_size v)
  · change s.readReg64 .x0 = l.workspace.base at work
    rw [Action.ARM64.scratchField,work]; exact Layout.queue_alignment v
  · rw [buffer]; exact v.actionsAligned
  · rw [buffer]; exact actionWrite
  · intro i hi
    rw [loan]
    obtain ⟨k,a⟩ := safe i hi
    exact ⟨fun h => k (spill _ (.inl h)),fun h => k (spill _ (.inr h)),a⟩

end Discv5.NodesRecord.ARM64

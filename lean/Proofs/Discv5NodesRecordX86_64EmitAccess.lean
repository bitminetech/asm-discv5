import Proofs.Discv5NodesRecordX86_64EmitInputs

namespace Discv5.NodesRecord.X86_64
open Discv5.Baseline
open Discv5.OnAddNode (RecordAt word64)
open Discv5.OnAddNode.X86_64 (reader atBase load64)
open Discv5.EmitFound.X86_64
open X86

set_option maxRecDepth 14000
set_option maxHeartbeats 1800000

variable {l : Layout} {s : Cpu} {wire : ByteArray} {r : ENRDecode.CheckedRecord}

open Discv5.OnAddNode (Inside)


theorem emit_entry {grants : EmitFound.X86_64.Grants} {prior : OnAddNode.Reader}
    (v : l.Valid) (arch : l.target = .x86_64)
    (sp : s.regs.rsp = l.childSP)
    (work : s.regs.rdi = l.workspace.base)
    (small : wire.size ≤ 300) (encoded : r.record.encode = .ok wire)
    (record : RecordAt (recordView l s.mem.read) wire)
    (queue : QueueReady l prior)
    (buffer : Action.X86_64.buffer s = l.actions.base)
    (cap : Action.X86_64.capacity s = l.actions.size)
    (used : Action.X86_64.used s = usedAt l prior)
    (running : s.ms = none)
    (forward : s.flags.df = false)
    (image : EmitFound.X86_64.ImageLoaded s.rip s.mem)
    (actionImage : Discv5.Action.X86_64.ImageLoaded (actionPC s.rip) s.mem)
    (zeroImage : Discv5.Zero.X86_64.ImageLoaded (zeroPC s.rip) s.mem)
    (copyImage : Discv5.Copy.X86_64.ImageLoaded (copyPC s.rip) s.mem)
    (codeValid : ∀ r ∈ imageRegions s, r.Valid)
    (codeBelow : 10192 ≤ s.rip.toNat)
    (code : ∀ t ∈ imageRegions s, t.Disjoint l.childStack ∧ t.Disjoint l.actions)
    (resume : canonical l.saved.base = true)
    (canon : canonical (EmitFound.X86_64.continuation s) = true)
    (exec : grants.executable (EmitFound.X86_64.continuation s))
    (outside : ∀ t ∈ imageRegions s, ¬t.Contains (EmitFound.X86_64.continuation s))
    (safe : ¬l.childStack.Contains (EmitFound.X86_64.continuation s) ∧
      ¬l.actions.Contains (EmitFound.X86_64.continuation s))
    (codeGrant : ∀ t ∈ imageRegions s, ∀ a, t.Contains a → grants.executable a ∧ canonical a = true)
    (read : ∀ a, l.workspace.Contains a ∨ l.stack.Contains a → grants.readable a ∧ canonical a = true)
    (write : ∀ a, l.childStack.Contains a → grants.writable a)
    (actions : ∀ a, l.actions.Contains a → grants.readable a ∧ grants.writable a ∧ canonical a = true) :
    EmitFound.X86_64.Entry grants l.actions.size s := by
  obtain ⟨off,extent,len,head,data,id,ctx⟩ :=
    emit_inputs (r := r) (s := s) v work small encoded record
  have room : 128 ≤ l.childSP.toNat :=
    Nat.le_trans (show 128 ≤ l.target.decoderBytes by rw [arch]; decide) (Layout.child_room v)
  have alignSP := Layout.child_alignment v
  rw [arch] at alignSP
  have loan : Action.X86_64.loan s = l.actions := by
    rw [Action.X86_64.loan,buffer,cap]
  have fits : Action.bufferHeader + Action.X86_64.used s ≤ l.actions.size := by rw [used]; exact queue.fits
  have aligned : Action.X86_64.used s % 8 = 0 := by rw [used]; exact queue.aligned
  have valid : (Region.mk (Action.X86_64.buffer s) l.actions.size).Valid := by
    rw [buffer]; exact v.actionsValid
  have spill := EmitX86_64.emit_spill v arch sp
  have ret : returnSlot s = l.link := by rw [returnSlot,sp,Layout.link,arch]; rfl
  have stable {t : Region} (hit : t ∈ readRegions s) := emit_separate (r := r) (s := s) v work small encoded record ret code hit
  have stacks (t : Region) (hit : t ∈ Action.X86_64.loan s :: readRegions s) :
      t.Disjoint (EmitFound.X86_64.stack s) ∧ t.Disjoint (actionStack s) := by
    have sep : t.Disjoint l.childStack := by
      apply Layout.emit_separation v
      exact (List.mem_cons.mp hit).imp (fun eq => eq.trans loan) (fun hr => (stable hr).1)
    exact ⟨fun a h k => sep a h (spill a (.inl k)),fun a h k => sep a h (spill a (.inr k))⟩
  have apart (t : Region) (hit : t ∈ readRegions s) : t.Disjoint (Action.X86_64.loan s) := by
    rw [loan]; exact (stable hit).2
  have bytes := (Layout.stack_partition v).2.1
  refine ⟨running,forward,image,actionImage,zeroImage,copyImage,codeValid,codeBelow,?_,?_,?_,
    canon,exec,?_,codeGrant,?_,?_,?_,?_,off,extent,len,?_,valid,cap,fits,aligned,?_,stacks,apart⟩
  · rw [sp]; exact room
  · rw [sp]; exact alignSP
  · have eq := Layout.savedSP l
    rw [arch] at eq
    rw [sp,← eq]
    exact (BitVec.sub_add_cancel _ _).symm ▸ resume
  · rw [loan]
    intro t hit
    simp only [List.mem_cons] at hit
    rcases hit with rfl|rfl|rfl|txt
    · exact fun h => safe.1 (spill _ (.inl h))
    · exact fun h => safe.1 (spill _ (.inr h))
    · exact safe.2
    · exact outside t txt
  · intro a hit
    have k := spill a hit
    obtain ⟨r,c⟩ := read a (.inr ((Layout.stack_partition v).2.2.1.2 a k))
    exact ⟨r,write a k,c⟩
  · rw [ret]
    intro t hit
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
    rcases hit with rfl|rfl|rfl|rfl
    · exact head.1
    · exact data.1
    · exact id.1
    · exact bytes.1
  · rw [ret]
    intro t hit a h
    apply read
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
    rcases hit with rfl|rfl|rfl|rfl|rfl
    · exact .inl (head.2 a h)
    · exact .inl (data.2 a h)
    · exact .inl (id.2 a h)
    · exact .inr (bytes.2 a h)
    · exact .inl (ctx.2 a h)
  · rw [work]; exact (Layout.emit_extent v).1
  · rw [work]; exact (Layout.emit_extent v).2
  · rw [loan]; exact actions

end Discv5.NodesRecord.X86_64

import ImportedProofs.Discv5PacketEncode.ARM64RunEnd

namespace Discv5.PacketEncode.ARM64

open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (stack pushed saved_length)

set_option maxHeartbeats 3200000
set_option maxRecDepth 40000

variable {p : Children} {calls : CallWords} {s t : State} {l : Layout} {i : Input}
    {f : Discv5.PacketEncode.Frame} {text : Address → Prop}
    {peer : Peer (packetScope l f text)} {tick : Nat} {tr : History}

private theorem initial_text (c : Entry p calls l f i text s) (q : Address) (hit : text q) :
    (checkedState l s i).mem.cells q = s.mem.cells q := by
  have same : (checkedState l s i).mem = spilled s := by
    obtain ⟨_,_,stored,_⟩ := setup_cursor s
    obtain ⟨_,_,_,_,_,_,_,_,_,before⟩ := input_abi (pushed s 6) i.flag.toBitVec
    exact (preflight_frame s.pc (initialArgs s i) l.recordCount
      (BitVec.ofNat 64 i.message.size) (BitVec.ofNat 64 l.packet.bytes)).1.trans (before.trans stored)
  have dis : ¬(stack s).Contains q :=
    fun seen => c.w.separate q (.inl (c.outside seen)) (.inl hit)
  rw [same,spilled,privateSP]
  exact stack_prefix_outside c.entry (by rw [saved_length]) dis

theorem Execution.text_permissions (c : Entry p calls l f i text s)
    (run : Execution p calls l f i text peer tick s tr t)
    (copy : Equal Copy.ARM64.requirements) (store : Equal StoreBE.ARM64.requirements)
    (q : Address) (hit : text q) : t.mem.perm q = s.mem.perm q := by
  by_cases ok : (l.statusChoice i).status = 0
  · have chosen : ∃ h n, l.statusChoice i = .write h n := by
      cases h : l.statusChoice i <;> rw [h] at ok
      · exact False.elim ((by decide : (6 : Address) ≠ 0) ok)
      · exact False.elim ((by decide : (1 : Address) ≠ 0) ok)
      · exact ⟨_,_,rfl⟩
    obtain ⟨_,_,choice⟩ := chosen
    obtain ⟨guard,_,_,a,prepared,s₁,s₂,_,_,blocks,mid,plain,u,header,first,ambient,frame,initial,ready⟩ :=
      start_encoding copy store c.w c.arch c.ptr c.entry c.data choice c.abi c.input (c.host ok)
    have cipher := c.cipher ok
    have current := cipher.initial.advance ambient frame.toReturnFrame
    obtain ⟨wire,target,published,last,returned,kept,outputs,_⟩ :=
      publish_wire copy c.w c.arch (buffer_sizes c.w.valid prepared) c.entry.relocations cipher
        current peer tick initial ready
    obtain ⟨ops,out,ending,_,_,_,mem,_⟩ :=
      return_success c.w c.arch c.ptr c.entry last (frame.toReturnFrame.join kept) outputs
    have path : Execution p calls l f i text peer tick s (.written ⟨blocks,plain,wire,ops⟩) out :=
      ⟨a,prepared,by rw [choice,s₁,s₂],guard,mid,u,target,header,first,published,ending⟩
    rw [run.unique c path,mem,returned.perm q hit,Memory.perm,initial_text c q hit]
    rfl
  · obtain ⟨_,out,path,_,_,_,same,_⟩ := rejected_run c.w.valid c.entry c.data c.read ok
    have other : Execution p calls l f i text peer tick s
        (.failed (finishTrace s (checkedState l s i) p)) out := ⟨ok,rfl,path⟩
    have dis : ¬(stack s).Contains q :=
      fun seen => c.w.separate q (.inl (c.outside seen)) (.inl hit)
    rw [run.unique c other,Memory.perm,same q dis]
    rfl

end Discv5.PacketEncode.ARM64

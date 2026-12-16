import ImportedProofs.Discv5PacketEncode.SeqWindow
import ImportedProofs.Discv5PacketEncode.X86_64ClearSequence

namespace Discv5.PacketEncode.X86_64
open X86

set_option maxRecDepth 32000
set_option maxHeartbeats 2800000

variable {base : Val} {p : Children} {calls : CallWords} {s : Cpu}

open Discv5.Baseline
open Discv5.Bucket.X86_64 (writeN_outside read_write_word)

open Crypto.X86_64 (byteView)
variable {l : Layout} {i : Input} {f : Discv5.PacketEncode.Frame}
    {text : Address → Prop}

open Discv5.Bucket.X86_64 (offset_in)
open Discv5.StoreBE.X86_64 (codeRegion output returnSlot)

structure SequenceRights (base : Address) (p : Children) (s : Cpu)
    (text : Address → Prop) : Prop where
  code : Region.Valid ⟨base,extent⟩
  parent : ∀ a, Region.Contains ⟨base,extent⟩ a → text a
  image : StoreBE.X86_64.ImageLoaded p.storeBE s.mem
  fit : (codeRegion p.storeBE).Valid
  child : ∀ a, (codeRegion p.storeBE).Contains a → text a
  outside : ¬(codeRegion p.storeBE).Contains (sitePC base 94)
  target : canonical p.storeBE = true
  loop : canonical (p.storeBE + 8#64) = true
  exit : canonical (p.storeBE + 30#64) = true
  continuation : canonical (sitePC base 94) = true

theorem sequence_entry (w : Workspace l f i text) (start : Cursor base calls 93 s)
    (rights : SequenceRights base p s text)
    (dest : s.regs.rdi = l.head + 607#64) (width : s.regs.rdx = 8#64)
    (arch : f.isa = .x86_64) (sp : s.regs.rsp = f.workingSP) :
    StoreBE.X86_64.Entry p.storeBE (sequenceStart base p s) ∧
    Region.Disjoint ⟨base,extent⟩ ⟨s.regs.rdi,8⟩ ∧
    (∀ a, Region.Contains ⟨base,extent⟩ a → offLink s a) := by
  let u := sequenceStart base p s
  have shape : output u = l.sequenceRegion := by
    change (⟨s.regs.rdi,s.regs.rdx.toNat⟩ : Region) = _
    rw [width,dest]
    rfl
  have ptr : u.regs.rsp = f.childSP := by
    change s.regs.rsp - 8#64 = _
    rw [sp]
    simp [Frame.childSP,Frame.linkSize,arch]
  have slot : returnSlot u = nativeRegion f.childLink := by
    unfold returnSlot nativeRegion
    rw [ptr,w.stack.callee_slots.2.2]
    simp [Frame.childLink,Frame.slot,Frame.linkSize,arch]
  have safe (q) (h : text q) : offLink s q :=
    away_link w.stack arch sp q
      (fun hit => w.separate q (.inl ((w.stack.area_address 1).2.2 _ hit)) (.inl h))
  have link : u.mem.readSize .q u.regs.rsp = sitePC base 94 := read_write_word s.mem _ _
  have loaded : StoreBE.X86_64.ImageLoaded p.storeBE u.mem := by
    unfold StoreBE.X86_64.ImageLoaded
    rw [← rights.image]
    unfold StoreBE.X86_64.memoryImage
    apply List.map_congr_left
    intro j hj
    exact congrArg UInt8.ofBitVec (writeN_outside s.mem _ _ (sitePC base 94) 8
      (safe _ (rights.child _ (offset_in rights.fit (List.mem_range.mp hj)))))
  refine ⟨⟨loaded,start.live,rfl,?_,rights.fit,?_,?_,?_,?_,rights.loop,rights.exit,
    by rw [link]; exact rights.continuation,by rw [link]; exact rights.outside⟩,?_,
    fun q h => safe q (rights.parent q h)⟩
  · rw [shape]; exact le_rfl
  · rw [shape]; exact w.sequence_window.1
  · rw [slot]; exact (w.stack.area_address 1).2.1
  · rw [ptr,w.stack.call_alignment.2.2.2.1]
    simp [Frame.linkSize,arch]
  · have d : u.regs.rdi = l.head + 607#64 := dest
    rw [shape,d]
    constructor
    · intro j hj k hk eq
      exact w.sequence_separate rights.child _ (offset_in rights.fit hk) (eq.symm ▸ w.sequence_byte j hj)
    · intro j hj k hk eq
      have inside : (returnSlot u).Contains (u.regs.rsp + BitVec.ofNat 64 k) :=
        offset_in (by rw [slot]; exact (w.stack.area_address 1).2.1 : (returnSlot u).Valid) hk
      rw [slot,eq] at inside
      exact w.header _ ⟨(w.stack.area_address 1).2.2 _ inside,w.sequence_window.2 _ (w.sequence_byte j hj)⟩
  · rw [dest]
    exact w.sequence_separate rights.parent

end Discv5.PacketEncode.X86_64

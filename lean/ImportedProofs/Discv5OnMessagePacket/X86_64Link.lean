import ImportedProofs.Discv5OnMessagePacket.X86_64Launch
import ImportedProofs.Discv5OnMessagePacket.Retained
import ImportedProofs.Discv5PacketEncode.X86_64Views

namespace Discv5.OnMessagePacket.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (continuation)
open Discv5.Bucket.X86_64 (writeN_outside read_write_word)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.X86_64 (byteView)
open SendMessage (Layout)
open PacketEncode (SameBytes)

set_option maxRecDepth 30000
set_option maxHeartbeats 1200000

theorem pushed_link {s t : Cpu} {l : Layout} {d : SendMessage.Input}
    (v : l.Valid d) (arch : l.isa = .x86_64)
    (sp : s.regs.rsp = resumeSP l)
    (ptr : t.regs.rsp = s.regs.rsp - 8) {link : Address}
    (mem : t.mem = (s.push .q link).mem) :
    t.regs.rsp = callSP l ∧ continuation t = link ∧
    Intact l (byteView s.mem) (byteView t.mem) ∧
    SameBytes (byteView s.mem) (byteView t.mem) (saves l) := by
  have eq : s.regs.rsp - 8 = callSP l := by
    rw [sp,callSP,resumeSP,saveDepth,arch]
    have bytes : l.linkBytes = 8 := by simp [Layout.linkBytes,PacketEncode.Frame.linkSize,arch]
    rw [bytes]
    change l.sp - 56#64 - 8#64 = l.sp - 64#64
    exact (show ∀ x : BitVec 64, x - 56#64 - 8#64 = x - 64#64 from by intro x; bv_decide) _
  have write : t.mem = s.mem.writeSize .q (s.regs.rsp - 8) link := mem
  refine ⟨ptr.trans eq,?_,retained_frame v ?_⟩
  · rw [continuation,write,ptr,read_write_word]
  have below : (callSP l).toNat = l.sp.toNat - 64 := by
    rw [callSP,lower_stack v (save_depth l)]
    simp [saveDepth,Layout.linkBytes,PacketEncode.Frame.linkSize,arch]
  have top := l.sp.isLt
  have room : 64 ≤ l.sp.toNat := by
    have fit := (save_depth l).trans v.stackRoom
    simpa [saveDepth,Layout.linkBytes,PacketEncode.Frame.linkSize,arch] using fit
  have bound : (⟨callSP l,8⟩ : Crypto.Baseline.Region).Valid := by
    change (callSP l).toNat + 8 ≤ 2^64
    omega
  intro q h
  rw [write,eq]
  change (s.mem.writeN (callSP l) link 8).read q = s.mem.read q
  apply writeN_outside
  intro k hk bad
  have hit : (Crypto.Baseline.Region.mk (callSP l) 8).Contains q := by
    rw [bad]
    exact caller_region_contains_offset _ bound k hk
  have bytes : l.linkBytes = 8 := by simp [Layout.linkBytes,PacketEncode.Frame.linkSize,arch]
  rw [← bytes] at hit
  rcases h with data | saved
  · apply packet_stack v data
    have low : l.stack.base.toNat = l.sp.toNat - l.depth := lower_stack v (Nat.le_refl _)
    have size : l.stack.bytes = l.depth + l.linkBytes := rfl
    have depth := v.stackRoom
    have fit := save_depth l
    rw [saveDepth,arch] at fit
    change 56 + l.linkBytes ≤ l.depth at fit
    change (callSP l).toNat ≤ q.toNat ∧ q.toNat < (callSP l).toNat + l.linkBytes at hit
    unfold Crypto.Baseline.Region.Contains
    omega
  · exact saves_call v saved hit

end Discv5.OnMessagePacket.X86_64

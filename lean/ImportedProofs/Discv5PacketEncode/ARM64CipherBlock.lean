import ImportedProofs.Discv5PacketEncode.ARM64WordSite

namespace Discv5.PacketEncode.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (read32_agrees offset_in)

set_option maxHeartbeats 2200000
set_option maxRecDepth 26000

variable {base : Addr} {p : Children} {calls : CallWords} {s : State}

variable {l : Layout} {i : Input}

open EthLibPacket.Networking.Discv5
variable {f : Discv5.PacketEncode.Frame} {a : Authdata}

open Crypto.HMACSHA256 (EncodedByteList)
variable {text : Address → Prop}

theorem cipher_block (w : Workspace l f i text)
    (rel : Relocations base p calls)
    (start : Cursor base calls 130 s)
    (site : InlineSite base l f text s)
    (arch : f.isa = .arm64)
    (sp : s.sp = f.workingSP) :
    let t := cipherListState s
    Path base calls s (cipherListTrace s) t ∧
    Cursor base calls 136 t ∧
    Ambient s t ∧ Preserved s t ∧ t.sp = s.sp ∧
    InlineSite base l f text t := by
  have word0 : OwnedWord l f (s.sp + 1040#64 + 16#64) := by
    rw [sp,BitVec.add_assoc]
    exact .stack (off := 1056) w (by rw [Frame.privateSize,arch]; decide) (by decide)
  have grant0 := site.word w word0
  have word1 : OwnedWord l f (s.sp + 1040#64 + 0#64) := by
    rw [sp,BitVec.add_assoc]
    exact .stack (off := 1040) w (by rw [Frame.privateSize,arch]; decide) (by decide)
  have grant1 := site.word w word1
  have word2 : OwnedWord l f (s.sp + 1040#64 + 8#64) := by
    rw [sp,BitVec.add_assoc]
    exact .stack (off := 1048) w (by rw [Frame.privateSize,arch]; decide) (by decide)
  have grant2 := site.word w word2
  have aligned : s.spAligned = true := Discv5.Bucket.ARM64.sp_aligned (by
    rw [sp]; exact w.stack.call_alignment.2.1)
  have run := cipherList_path rel start site.valid aligned
    grant0.1 grant0.2 grant1.1 grant1.2 grant2.1 grant2.2
  let t := cipherListState s
  have ambient : Ambient s t := by
    refine ⟨rfl,rfl,?_⟩
    have memory := run.2.2.2.2.2.1
    rw [show t.mem = _ from memory]
    exact ((AccessKept.word s.mem _ _).trans (.word _ _ _)).trans (.word _ _ _)
  exact ⟨run.1,run.2.1,ambient,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,
    site.valid,site.mapped,ambient.access.data site.rights⟩

end Discv5.PacketEncode.ARM64

import Proofs.ARM64.ImportedFetchMemory
import ImportedProofs.Discv5PacketEncode.ARM64HeaderAccess
import ImportedProofs.Discv5PacketEncode.OwnedWord
import ImportedProofs.Discv5PacketEncode.ARM64FinishClear
import ImportedProofs.Discv5PacketEncode.ARM64Slots
import ImportedProofs.Discv5PacketEncode.ARM64PublishSlot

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

open Crypto.ARM64.Imported (allPerm_true_iff)

theorem AccessKept.word (m : Memory) (addr value : Address) :
    AccessKept m (m.write64 addr value) := by
  rw [Discv5.Bucket.ARM64.write64_bytes]
  exact .bytes _ _ _

theorem InlineSite.word (site : InlineSite base l f text s) (w : Workspace l f i text)
    {addr : Address} (word : OwnedWord l f addr) :
    s.mem.canWrite addr 8 = true ∧
    ∀ k < 8, ¬Region.Contains ⟨base,624⟩ (addr + BitVec.ofNat 64 k) := by
  refine ⟨?_,word.separate w site.mapped⟩
  rw [Memory.canWrite,allPerm_true_iff]
  intro k hk
  have h := site.rights.writable _ (word.owned k hk)
  simpa [Memory.canWrite,Memory.allPerm] using h

theorem InlineSite.stack (site : InlineSite base l f text s)
    (w : Workspace l f i text) (sp : s.sp = f.workingSP) {off : Nat}
    (room : off + 8 ≤ f.privateSize) (align : off % 8 = 0) :
    s.mem.canWrite (s.sp + BitVec.ofNat 64 off) 8 = true ∧
    ∀ k < 8, ¬Region.Contains ⟨base,624⟩ (s.sp + BitVec.ofNat 64 off + BitVec.ofNat 64 k) := by
  rw [sp]
  exact site.word w (.stack w room align)

end Discv5.PacketEncode.ARM64

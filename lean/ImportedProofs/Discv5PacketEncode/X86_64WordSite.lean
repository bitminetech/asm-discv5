import ImportedProofs.Discv5PacketEncode.X86_64HeaderAccess
import ImportedProofs.Discv5PacketEncode.OwnedWord
import ImportedProofs.Discv5PacketEncode.X86_64FinishClear
import ImportedProofs.Discv5PacketEncode.X86_64Slots
import ImportedProofs.Discv5PacketEncode.X86_64PublishSlot

namespace Discv5.PacketEncode.X86_64
open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (read_write_word writeN_outside offset_in)
open Discv5.Copy.X86_64 (Grants)

set_option maxHeartbeats 3400000
set_option maxRecDepth 26000

variable {base : Val} {p : Children} {calls : CallWords} {s : Cpu}

open Crypto.X86_64 (byteView)

variable {l : Layout} {i : Input} {g : Grants}

open EthLibPacket.Networking.Discv5
variable {f : Discv5.PacketEncode.Frame} {a : Authdata}

open Crypto.HMACSHA256 (EncodedByteList)
variable {text : Address → Prop}

theorem InlineSite.word (site : InlineSite base g l f text) (w : Workspace l f i text)
    {addr : Address} (word : OwnedWord l f addr) :
    (∀ k < 8, g.writable (addr + BitVec.ofNat 64 k)) ∧
    ∀ k < 8, ¬Region.Contains ⟨base,extent⟩ (addr + BitVec.ofNat 64 k) :=
  ⟨fun k hk => site.rights.writable _ (word.owned k hk),word.separate w site.mapped⟩

theorem InlineSite.stack (site : InlineSite base g l f text)
    (w : Workspace l f i text) (sp : s.regs.rsp = f.workingSP) {off : Nat}
    (room : off + 8 ≤ f.privateSize) (align : off % 8 = 0) :
    ∀ k < 8, ¬Region.Contains ⟨base,extent⟩ (s.regs.rsp + BitVec.ofNat 64 off + BitVec.ofNat 64 k) := by
  rw [sp]
  exact (site.word w (.stack w room align)).2

end Discv5.PacketEncode.X86_64

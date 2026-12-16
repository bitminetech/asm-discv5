import ImportedProofs.Discv5PacketEncode.X86_64WordSite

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

theorem wire_block (w : Workspace l f i text)
    (rel : Relocations base p calls)
    (start : Cursor base calls 115 s)
    (site : InlineSite base g l f text)
    (sizes : Buffers l i a)
    (out : s.regs.r14 = l.packet.base) :
    let t := wireListState base s
    Path base s (wireListTrace base s) t ∧
    Cursor base calls 118 t ∧
    Ambient s t ∧ Preserved s t ∧ t.regs.rsp = s.regs.rsp := by
  have word0 : OwnedWord l f (s.regs.r14 + 8#64) := by
    rw [out]
    exact .packet (off := 8) w sizes (by decide) (by decide)
  have grant0 := site.word w word0
  have word1 : OwnedWord l f (s.regs.r14 + 16#64) := by
    rw [out]
    exact .packet (off := 16) w sizes (by decide) (by decide)
  have grant1 := site.word w word1
  have run := wireList_path rel start site.valid
    grant0.2 grant1.2
  let t := wireListState base s
  have ambient : Ambient s t :=
    rfl
  exact ⟨run.1,run.2.1,ambient,⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl⟩

end Discv5.PacketEncode.X86_64

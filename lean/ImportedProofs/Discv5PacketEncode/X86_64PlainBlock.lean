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

theorem plain_block (w : Workspace l f i text)
    (rel : Relocations base p calls)
    (start : Cursor base calls 98 s)
    (site : InlineSite base g l f text)
    (arch : f.isa = .x86_64)
    (sp : s.regs.rsp = f.workingSP) :
    let t := plainListState base s
    Path base s (plainListTrace base s) t ∧
    Cursor base calls 103 t ∧
    Ambient s t ∧ Preserved s t ∧ t.regs.rsp = s.regs.rsp := by
  have word0 : OwnedWord l f (s.regs.rsp + 16#64) := by
    rw [sp]
    exact .stack (off := 16) w (by rw [Frame.privateSize,arch]; decide) (by decide)
  have grant0 := site.word w word0
  have word1 : OwnedWord l f (s.regs.rsp + 0#64) := by
    rw [sp]
    exact .stack (off := 0) w (by rw [Frame.privateSize,arch]; decide) (by decide)
  have grant1 := site.word w word1
  have word2 : OwnedWord l f (s.regs.rsp + 8#64) := by
    rw [sp]
    exact .stack (off := 8) w (by rw [Frame.privateSize,arch]; decide) (by decide)
  have grant2 := site.word w word2
  have run := plainList_path rel start site.valid
    grant0.2 grant1.2 grant2.2
  let t := plainListState base s
  have ambient : Ambient s t :=
    rfl
  exact ⟨run.1,run.2.1,ambient,⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl⟩

end Discv5.PacketEncode.X86_64
